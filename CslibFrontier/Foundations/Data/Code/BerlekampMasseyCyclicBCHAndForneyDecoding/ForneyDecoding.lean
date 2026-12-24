/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.PolynomialRecurrence
public import CslibFrontier.Foundations.Algebra.Polynomial.Euclid
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.CyclicCodes

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# BCH Key Equation, Sugiyama Euclidean Solver, and Computable BM–Chien–Forney Decoding

Purely algebraic, zero-`Real`, zero-`Complex` syndrome decoding for alternant/BCH/Reed–Solomon
codes over arbitrary fields (including characteristic `2`):

* the key equation `Λ * S ≡ Ω (mod X ^ r)`, coprimality of `(Λ, Ω)`, Chien root
  identification `Λ(loc i⁻¹) = 0 ↔ e i ≠ 0`, and Forney's characteristic-free formal-derivative
  error-magnitude formula;
* uniqueness of coprime key-equation solutions up to a nonzero scalar;
* Sugiyama's truncated extended Euclidean solver `sugiyamaKeySolvePrefix` and its exactness proof;
* the fully computable all-field Berlekamp–Massey–Chien–Forney decoder `bmForneyDecode` correcting
  all error vectors of Hamming weight `≤ t`.

## Main definitions

* `Cslib.Code.BerlekampMasseyBCHForney.IsAlternantBCHWord`: `2 * t` consecutive parity checks at
  nonzero distinct error locators `loc : Fin n → F`.
* `Cslib.Code.BerlekampMasseyBCHForney.bchSyndromePoly`,
  `Cslib.Code.BerlekampMasseyBCHForney.bchErrorLocator`,
  `Cslib.Code.BerlekampMasseyBCHForney.bchErrorEvaluator`: syndrome, error-locator, and
  error-evaluator polynomials.
* `Cslib.Code.BerlekampMasseyBCHForney.bchSyndromePrefix`,
  `Cslib.Code.BerlekampMasseyBCHForney.bchLocatorOn`,
  `Cslib.Code.BerlekampMasseyBCHForney.bchEvaluatorOn`: the same polynomials for any number of
  checks and any prescribed set of positions.
* `Cslib.Code.BerlekampMasseyBCHForney.LFSRConfig.connectionPoly`: the connection polynomial of a
  register.
* `Cslib.Code.BerlekampMasseyBCHForney.sugiyamaKeySolvePrefix`: truncated Euclidean
  solver.
* `Cslib.Code.BerlekampMasseyBCHForney.bmForneyDecode`: fully computable Berlekamp–Massey–Chien–
  Forney decoder over any `[Field F] [DecidableEq F]`.

## Main results

* `Cslib.Code.BerlekampMasseyBCHForney.bch_key_equation_and_forney_formula`: key equation,
  coprimality, root characterization, and Forney error-magnitude formula.
* `Cslib.Code.BerlekampMasseyBCHForney.forney_formula_of_cover`: correction with a locator
  containing the entire error support and possibly additional erasures.
* `Cslib.Code.BerlekampMasseyBCHForney.bch_key_equation_unique_up_to_unit`: scalar uniqueness of
  coprime key-equation solutions.
* `Cslib.Code.BerlekampMasseyBCHForney.sugiyamaKeySolve_eq_locator_evaluator`: exact recovery of
  `(Λ, Ω)` by `sugiyamaKeySolvePrefix`.
* `Cslib.Code.BerlekampMasseyBCHForney.berlekampMassey_eq_locator_evaluator`: exact recovery of
  the error count, locator and evaluator from the syndrome prefix.
* `Cslib.Code.BerlekampMasseyBCHForney.bmForneyDecode_eq_of_weight_le`: unconditional all-field
  unique-decoding correctness of `bmForneyDecode` up to weight `t`.

## Implementation notes

* `bmForneyDecode` caches the `2 * t` syndromes and the `L` evaluator coefficients in finite
  `Array F` buffers so kernel evaluation (`decide +kernel`) runs in polynomial time over finite
  fields and `ℚ`.
* The components of `bch_key_equation_and_forney_formula` are factored into individual mathematical
  lemmas (`bchErrorLocator_coeff_zero`, `bchErrorLocator_natDegree`, `bchEvaluatorOn_eval_inv`,
  `isCoprime_bchErrorLocator_bchErrorEvaluator`, `bch_key_equation_dvd`,
  `bchErrorLocator_eval_inv_eq_zero_iff`, `bch_forney_formula`).
* The solver now accepts the number of parity checks, including odd lengths. For
  correction radius `t` using an even prefix, pass `2 * t`.

## References

* [R. M. Roth, *Introduction to Coding Theory*, 2006, §§6.3–6.4, pp. 185–194][Roth2006]

* G. D. Forney Jr., *On decoding BCH codes*, IEEE Trans. Inform. Theory 11 (1965), 549–557.
* E. R. Berlekamp, *Algebraic Coding Theory*, McGraw-Hill, 1968.
* J. L. Massey, *Shift-register synthesis and BCH decoding*, IEEE Trans. Inform. Theory 15 (1969),
  122–127.
* Y. Sugiyama, M. Kasahara, S. Hirasawa, and T. Namekawa, *A method for solving key equation for
  decoding Goppa codes*, Inform. and Control 27 (1975), 87–99.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Code.BerlekampMasseyBCHForney

open scoped BigOperators

universe u

section Field

variable {F : Type u} [Field F]

/-! ### Syndrome, error-locator, and error-evaluator polynomials -/

/-- `c : Fin n → F` satisfies the `2 * t` consecutive BCH/Reed–Solomon parity checks at nonzero
distinct error locators `loc : Fin n → F` starting at exponent `b`. -/
@[expose] def IsAlternantBCHWord {n : ℕ} (loc : Fin n → F) (b t : ℕ) (c : Fin n → F) : Prop :=
  ∀ j : Fin (2 * t), ∑ i : Fin n, c i * loc i ^ (b + j.val) = 0

/-- Syndrome polynomial with any number of consecutive checks, including odd lengths. -/
@[expose] noncomputable def bchSyndromePrefix {n : ℕ} (loc : Fin n → F) (b r : ℕ)
    (w : Fin n → F) : Polynomial F :=
  ∑ j ∈ Finset.range r, Polynomial.monomial j (∑ i, w i * loc i ^ (b + j))

theorem bchSyndromePrefix_coeff {n : ℕ} (loc : Fin n → F) (b r : ℕ) (w : Fin n → F)
    {j : ℕ} (hj : j < r) :
    (bchSyndromePrefix loc b r w).coeff j = ∑ i, w i * loc i ^ (b + j) := by
  rw [bchSyndromePrefix, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range,
    ite_eq_left hj]

/-- Syndrome polynomial `S(X) = ∑_{j < 2t} (∑_i r_i * loc_i ^ (b + j)) * X ^ j`. -/
@[expose] noncomputable def bchSyndromePoly {n : ℕ} (loc : Fin n → F) (b t : ℕ)
    (r : Fin n → F) : Polynomial F :=
  bchSyndromePrefix loc b (2 * t) r

/-- A locator on a prescribed set of positions, including known erasures whose
received values may already be correct. -/
@[expose] noncomputable def bchLocatorOn {ι : Type*} (loc : ι → F) (E : Finset ι) :
    Polynomial F :=
  ∏ i ∈ E, (1 - Polynomial.C (loc i) * Polynomial.X)

/-- Error-locator polynomial `Λ(X) = ∏_{i : e i ≠ 0} (1 - loc i * X)`. -/
@[expose] noncomputable def bchErrorLocator [DecidableEq F] {n : ℕ}
    (loc : Fin n → F) (e : Fin n → F) : Polynomial F :=
  bchLocatorOn loc (Finset.univ.filter fun i => e i ≠ 0)

/-- Error evaluator on a prescribed support, allowing zero magnitudes at erasures. -/
@[expose] noncomputable def bchEvaluatorOn {n : ℕ} (loc : Fin n → F) (b : ℕ)
    (e : Fin n → F) (E : Finset (Fin n)) : Polynomial F :=
  ∑ i ∈ E, Polynomial.C (e i * loc i ^ b) * bchLocatorOn loc (E.erase i)

/-- Error-evaluator polynomial
`Ω(X) = ∑_{i : e i ≠ 0} e i * loc i ^ b * ∏_{k ≠ i} (1 - loc k * X)`. -/
@[expose] noncomputable def bchErrorEvaluator [DecidableEq F] {n : ℕ}
    (loc : Fin n → F) (b : ℕ) (e : Fin n → F) : Polynomial F :=
  bchEvaluatorOn loc b e (Finset.univ.filter fun i => e i ≠ 0)

/-! ### Key equation and Forney's formal-derivative formula -/

private theorem degree_lt_coe_iff {p : Polynomial F} {k : ℕ} :
    p.degree < (k : WithBot ℕ) ↔ p = 0 ∨ p.natDegree < k := by
  rcases eq_or_ne p 0 with rfl | hne
  · simp
  · simp [hne, Polynomial.degree_eq_natDegree hne]

private theorem one_sub_C_mul_X_natDegree_and_ne_zero {a : F} (ha : a ≠ 0) :
    (1 - Polynomial.C a * Polynomial.X).natDegree = 1 ∧
      (1 - Polynomial.C a * Polynomial.X) ≠ 0 := by
  have h : 1 - Polynomial.C a * Polynomial.X = Polynomial.C (-a) * Polynomial.X + 1 := by
    rw [map_neg]
    ring
  have hdeg : (1 - Polynomial.C a * Polynomial.X).natDegree = 1 := by
    rw [h, Polynomial.natDegree_add_eq_left_of_natDegree_lt,
      Polynomial.natDegree_C_mul_X _ (neg_ne_zero.mpr ha)]
    rw [Polynomial.natDegree_one, Polynomial.natDegree_C_mul_X _ (neg_ne_zero.mpr ha)]
    exact one_pos
  exact ⟨hdeg, fun h0 => by simp [h0] at hdeg⟩

private theorem eval_sum_erase_linear_factors {n : ℕ}
    {loc : Fin n → F} (hloc_ne : ∀ i : Fin n, loc i ≠ 0) (E : Finset (Fin n))
    (f : Fin n → Polynomial F) {i : Fin n} (hi : i ∈ E) :
    (∑ j ∈ E, f j * ∏ k ∈ E.erase j, (1 - Polynomial.C (loc k) * Polynomial.X)).eval (loc i)⁻¹ =
      (f i).eval (loc i)⁻¹ * ∏ k ∈ E.erase i, (1 - loc k * (loc i)⁻¹) := by
  rw [Polynomial.eval_finsetSum, Finset.sum_eq_single i]
  · simp [Polynomial.eval_prod]
  · intro j _ hji
    rw [Polynomial.eval_mul, Polynomial.eval_prod, Finset.prod_eq_zero
      (Finset.mem_erase.mpr ⟨hji.symm, hi⟩), mul_zero]
    simp [mul_inv_cancel₀ (hloc_ne i)]
  · exact fun hnot => absurd hi hnot

private theorem prod_erase_one_sub_loc_inv_ne_zero {n : ℕ} {loc : Fin n → F}
    (hloc_ne : ∀ i : Fin n, loc i ≠ 0) (hloc_inj : Function.Injective loc)
    (E : Finset (Fin n)) (i : Fin n) :
    (∏ k ∈ E.erase i, (1 - loc k * (loc i)⁻¹)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hk h0 => (Finset.mem_erase.mp hk).1
    (hloc_inj ((mul_inv_eq_one₀ (hloc_ne i)).mp (sub_eq_zero.mp h0).symm))

private theorem bchErrorLocator_coeff_zero [DecidableEq F] {n : ℕ}
    (loc e : Fin n → F) :
    (bchErrorLocator loc e).coeff 0 = 1 := by
  simp [Polynomial.coeff_zero_eq_eval_zero, bchErrorLocator, bchLocatorOn, Polynomial.eval_prod]

private theorem bchLocatorOn_natDegree {ι : Type*} {loc : ι → F} (hne : ∀ i, loc i ≠ 0)
    (E : Finset ι) : (bchLocatorOn loc E).natDegree = E.card := by
  rw [bchLocatorOn, Polynomial.natDegree_prod E _ fun i _ =>
    (one_sub_C_mul_X_natDegree_and_ne_zero (hne i)).2]
  simp [fun i => (one_sub_C_mul_X_natDegree_and_ne_zero (hne i)).1]

private theorem bchErrorLocator_natDegree [DecidableEq F] {n : ℕ}
    {loc : Fin n → F} (hloc_ne : ∀ i : Fin n, loc i ≠ 0) (e : Fin n → F) :
    (bchErrorLocator loc e).natDegree = cyclicWordWeight e :=
  bchLocatorOn_natDegree hloc_ne _

private theorem bchEvaluatorOn_bound {n : ℕ} {loc : Fin n → F} (hne : ∀ i, loc i ≠ 0)
    (b : ℕ) (e : Fin n → F) (E : Finset (Fin n)) :
    bchEvaluatorOn loc b e E = 0 ∨ (bchEvaluatorOn loc b e E).natDegree < E.card := by
  rcases E.eq_empty_or_nonempty with rfl | h
  · exact Or.inl (by simp [bchEvaluatorOn])
  · refine Or.inr (Nat.lt_of_le_of_lt ?_ (Nat.sub_lt (Finset.card_pos.mpr h) one_pos))
    refine Polynomial.natDegree_sum_le_of_forall_le E _ fun i hi =>
      (Polynomial.natDegree_C_mul_le _ _).trans_eq ?_
    rw [bchLocatorOn_natDegree hne, Finset.card_erase_of_mem hi]

private theorem bchErrorEvaluator_eq_zero_or_natDegree_lt [DecidableEq F] {n : ℕ}
    {loc : Fin n → F} (hloc_ne : ∀ i : Fin n, loc i ≠ 0) (b : ℕ) (e : Fin n → F) :
    bchErrorEvaluator loc b e = 0 ∨ (bchErrorEvaluator loc b e).natDegree < cyclicWordWeight e :=
  bchEvaluatorOn_bound hloc_ne b e _

private theorem bchEvaluatorOn_eval_inv {n : ℕ} {loc : Fin n → F} (hne : ∀ i, loc i ≠ 0)
    (b : ℕ) (e : Fin n → F) {E : Finset (Fin n)} {i : Fin n} (hi : i ∈ E) :
    (bchEvaluatorOn loc b e E).eval (loc i)⁻¹ =
      e i * loc i ^ b * ∏ k ∈ E.erase i, (1 - loc k * (loc i)⁻¹) := by
  have h := eval_sum_erase_linear_factors hne E (fun j => Polynomial.C (e j * loc j ^ b)) hi
  rwa [Polynomial.eval_C] at h

private theorem isCoprime_bchErrorLocator_bchErrorEvaluator [DecidableEq F] {n : ℕ}
    {loc : Fin n → F} (hloc_ne : ∀ i : Fin n, loc i ≠ 0) (hloc_inj : Function.Injective loc)
    (b : ℕ) (e : Fin n → F) :
    IsCoprime (bchErrorLocator loc e) (bchErrorEvaluator loc b e) := by
  set E := Finset.univ.filter fun i : Fin n => e i ≠ 0
  set Ω := bchErrorEvaluator loc b e
  unfold bchErrorLocator bchLocatorOn
  refine IsCoprime.prod_left fun i hi => ?_
  have hev_ne : Ω.eval (loc i)⁻¹ ≠ 0 := by
    rw [show Ω = bchEvaluatorOn loc b e E from rfl, bchEvaluatorOn_eval_inv hloc_ne b e hi]
    exact mul_ne_zero (mul_ne_zero (Finset.mem_filter.mp hi).2 (pow_ne_zero b (hloc_ne i)))
      (prod_erase_one_sub_loc_inv_ne_zero hloc_ne hloc_inj E i)
  have hdm := Polynomial.modByMonic_add_div Ω (Polynomial.X - Polynomial.C (loc i)⁻¹)
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hdm
  have hlin : Polynomial.C (loc i)⁻¹ * (1 - Polynomial.C (loc i) * Polynomial.X) =
      -(Polynomial.X - Polynomial.C (loc i)⁻¹) := by
    rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hloc_ne i), map_one, one_mul]
    ring
  refine ⟨Polynomial.C ((Ω.eval (loc i)⁻¹)⁻¹ * (loc i)⁻¹) *
      (Ω /ₘ (Polynomial.X - Polynomial.C (loc i)⁻¹)), Polynomial.C (Ω.eval (loc i)⁻¹)⁻¹, ?_⟩
  calc Polynomial.C ((Ω.eval (loc i)⁻¹)⁻¹ * (loc i)⁻¹) *
          (Ω /ₘ (Polynomial.X - Polynomial.C (loc i)⁻¹)) *
          (1 - Polynomial.C (loc i) * Polynomial.X) +
        Polynomial.C (Ω.eval (loc i)⁻¹)⁻¹ * Ω
      = Polynomial.C (Ω.eval (loc i)⁻¹)⁻¹ *
          (Ω + Polynomial.C (loc i)⁻¹ * (1 - Polynomial.C (loc i) * Polynomial.X) *
            (Ω /ₘ (Polynomial.X - Polynomial.C (loc i)⁻¹))) := by
          rw [map_mul]
          ring
    _ = Polynomial.C (Ω.eval (loc i)⁻¹)⁻¹ * Polynomial.C (Ω.eval (loc i)⁻¹) := by
          rw [hlin, neg_mul, ← sub_eq_add_neg, ← eq_sub_of_add_eq hdm]
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hev_ne, map_one]

private theorem bch_key_equation_dvd_on {n : ℕ} (loc : Fin n → F) (b r : ℕ)
    {c e : Fin n → F} (hc : ∀ j < r, ∑ i, c i * loc i ^ (b + j) = 0)
    (E : Finset (Fin n)) (cover : ∀ i, e i ≠ 0 → i ∈ E) :
    Polynomial.X ^ r ∣ (bchLocatorOn loc E * bchSyndromePrefix loc b r (c + e) -
      bchEvaluatorOn loc b e E) := by
  have hsyn (j : ℕ) (hj : j < r) :
      (∑ i : Fin n, (c + e) i * loc i ^ (b + j)) = ∑ i ∈ E, e i * loc i ^ (b + j) := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hc j hj, zero_add]
    exact (Finset.sum_subset (Finset.subset_univ E) fun i _ hnot => by
      rw [not_not.mp (mt (cover i) hnot), zero_mul]).symm
  have hS_eq : bchSyndromePrefix loc b r (c + e) =
      ∑ i ∈ E, Polynomial.C (e i * loc i ^ b) *
        ∑ j ∈ Finset.range r, (Polynomial.C (loc i) * Polynomial.X) ^ j := by
    rw [bchSyndromePrefix,
      Finset.sum_congr rfl fun j hj => by rw [hsyn j (Finset.mem_range.mp hj), map_sum],
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      mul_assoc, ← pow_add]
  rw [hS_eq, bchEvaluatorOn, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i hi => ?_
  have hsplit : bchLocatorOn loc E = (1 - Polynomial.C (loc i) * Polynomial.X) *
      bchLocatorOn loc (E.erase i) :=
    (Finset.mul_prod_erase E (fun k => 1 - Polynomial.C (loc k) * Polynomial.X) hi).symm
  rw [hsplit, show (1 - Polynomial.C (loc i) * Polynomial.X) * bchLocatorOn loc (E.erase i) *
      (Polynomial.C (e i * loc i ^ b) *
        ∑ j ∈ Finset.range r, (Polynomial.C (loc i) * Polynomial.X) ^ j) -
      Polynomial.C (e i * loc i ^ b) * bchLocatorOn loc (E.erase i) =
      Polynomial.C (e i * loc i ^ b) * bchLocatorOn loc (E.erase i) *
        ((1 - Polynomial.C (loc i) * Polynomial.X) *
          (∑ j ∈ Finset.range r, (Polynomial.C (loc i) * Polynomial.X) ^ j) - 1) by ring,
    mul_neg_geom_sum, sub_sub_cancel_left, mul_pow]
  exact dvd_mul_of_dvd_right (dvd_neg.mpr (dvd_mul_left (Polynomial.X ^ r) _)) _

private theorem bch_key_equation_dvd [DecidableEq F] {n : ℕ}
    (loc : Fin n → F) (b r : ℕ) {c e : Fin n → F}
    (hc : ∀ j < r, ∑ i, c i * loc i ^ (b + j) = 0) :
    Polynomial.X ^ r ∣
      (bchErrorLocator loc e * bchSyndromePrefix loc b r (c + e) - bchErrorEvaluator loc b e) :=
  bch_key_equation_dvd_on loc b r hc
    (Finset.univ.filter fun i => e i ≠ 0)
    (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- Reciprocal roots detect precisely the selected positions, even at an erasure
whose supplied value happens to be correct. -/
theorem bchLocatorOn_eval_inv_eq_zero_iff {ι : Type*} {loc : ι → F} (hne : ∀ i, loc i ≠ 0)
    (hinj : Function.Injective loc) (E : Finset ι) (i : ι) :
    (bchLocatorOn loc E).eval (loc i)⁻¹ = 0 ↔ i ∈ E := by
  rw [bchLocatorOn, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  refine ⟨fun ⟨k, hk, h0⟩ => ?_, fun hi => ⟨i, hi, by simp [mul_inv_cancel₀ (hne i)]⟩⟩
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, sub_eq_zero] at h0
  exact hinj ((mul_inv_eq_one₀ (hne i)).mp h0.symm) ▸ hk

/-- For distinct nonzero locators the reciprocal roots identify the error support. -/
theorem bchErrorLocator_eval_inv_eq_zero_iff [DecidableEq F] {n : ℕ}
    {loc : Fin n → F} (hloc_ne : ∀ i : Fin n, loc i ≠ 0) (hloc_inj : Function.Injective loc)
    (e : Fin n → F) (i : Fin n) :
    (bchErrorLocator loc e).eval (loc i)⁻¹ = 0 ↔ e i ≠ 0 := by
  rw [bchErrorLocator, bchLocatorOn_eval_inv_eq_zero_iff hloc_ne hloc_inj,
    Finset.mem_filter, and_iff_right (Finset.mem_univ i)]

/-- Forney recovery on a prescribed support, including a nonzero derivative at every point. -/
theorem bch_forney_formula {n : ℕ}
    {loc : Fin n → F} (hloc_ne : ∀ i : Fin n, loc i ≠ 0) (hloc_inj : Function.Injective loc)
    (b : ℕ) (e : Fin n → F) {E : Finset (Fin n)} {i : Fin n} (hi : i ∈ E) :
    (bchLocatorOn loc E).derivative.eval (loc i)⁻¹ ≠ 0 ∧
      e i = -loc i * (loc i ^ b)⁻¹ * (bchEvaluatorOn loc b e E).eval (loc i)⁻¹ *
        ((bchLocatorOn loc E).derivative.eval (loc i)⁻¹)⁻¹ := by
  have hprod_ne := prod_erase_one_sub_loc_inv_ne_zero hloc_ne hloc_inj E i
  have hderiv_eval :
      (bchLocatorOn loc E).derivative.eval (loc i)⁻¹ =
        -loc i * ∏ k ∈ E.erase i, (1 - loc k * (loc i)⁻¹) := by
    have hderiv_eq : (bchLocatorOn loc E).derivative =
        ∑ j ∈ E, (1 - Polynomial.C (loc j) * Polynomial.X).derivative *
          ∏ k ∈ E.erase j, (1 - Polynomial.C (loc k) * Polynomial.X) := by
      rw [bchLocatorOn, Polynomial.derivative_prod_finset]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hderiv_eq, eval_sum_erase_linear_factors hloc_ne E _ hi]
    simp
  refine ⟨hderiv_eval ▸ mul_ne_zero (neg_ne_zero.mpr (hloc_ne i)) hprod_ne, ?_⟩
  rw [bchEvaluatorOn_eval_inv hloc_ne b e hi, hderiv_eval, mul_inv, inv_neg]
  set P : F := ∏ k ∈ E.erase i, (1 - loc k * (loc i)⁻¹)
  calc e i = e i * (loc i * (loc i)⁻¹) * ((loc i ^ b)⁻¹ * loc i ^ b) * (P * P⁻¹) := by
        rw [mul_inv_cancel₀ (hloc_ne i), inv_mul_cancel₀ (pow_ne_zero b (hloc_ne i)),
          mul_inv_cancel₀ hprod_ne, mul_one, mul_one, mul_one]
    _ = -loc i * (loc i ^ b)⁻¹ * (e i * loc i ^ b * P) * (-(loc i)⁻¹ * P⁻¹) := by ring

open Polynomial in
/-- Forney correction with a locator covering the error support. Every selected root
has nonzero derivative. With at least as many checks as selected positions, the
truncated product gives the correct magnitude even at a zero-valued erasure. -/
theorem forney_formula_of_cover {n b r : ℕ} {loc : Fin n → F} (hne : ∀ i, loc i ≠ 0)
    (hinj : Function.Injective loc) {w c : Fin n → F}
    (hc : ∀ j < r, ∑ i, c i * loc i ^ (b + j) = 0)
    (E : Finset (Fin n)) (cover : ∀ i, w i ≠ c i → i ∈ E) (size : E.card ≤ r)
    {i : Fin n} (hi : i ∈ E) :
    let Λ := bchLocatorOn loc E
    let Ω := (Λ * bchSyndromePrefix loc b r w) %ₘ (X ^ r)
    Λ.derivative.eval (loc i)⁻¹ ≠ 0 ∧
      w i - c i = -loc i * (loc i ^ b)⁻¹ * Ω.eval (loc i)⁻¹ * (Λ.derivative.eval (loc i)⁻¹)⁻¹ := by
  have hk := bch_key_equation_dvd_on loc b r (e := w - c) hc E
    (fun j hj => cover j (sub_ne_zero.mp hj))
  rw [add_sub_cancel] at hk
  have hm := monic_X_pow (R := F) r
  have hd : (bchEvaluatorOn loc b (w - c) E).degree < (X ^ r : F[X]).degree := by
    rw [degree_X_pow, degree_lt_coe_iff]
    exact (bchEvaluatorOn_bound hne b (w - c) E).imp_right (lt_of_lt_of_le · size)
  dsimp only
  rw [modByMonic_eq_of_dvd_sub hm hk, (modByMonic_eq_self_iff hm).mpr hd]
  exact bch_forney_formula hne hinj b (w - c) hi

/-- **Key equation and Forney's formal-derivative formula (1965):** over any field `F` (including
`CharP F 2`), for distinct nonzero locators `loc`, codeword `c`, and arbitrary error `e`,
`(Λ, Ω)` is coprime with `Λ(0) = 1`, `deg Λ = wt(e)`, `deg Ω < wt(e)`, solves
`Λ * S ≡ Ω (mod X ^ r)`, identifies error positions via `Λ(loc i⁻¹) = 0 ↔ e i ≠ 0`, and
recovers every nonzero `e i` via `-loc i * (loc i ^ b)⁻¹ * Ω(loc i⁻¹) * (Λ'(loc i⁻¹))⁻¹`. -/
theorem bch_key_equation_and_forney_formula [DecidableEq F] {n : ℕ}
    (loc : Fin n → F) (hloc_ne : ∀ i : Fin n, loc i ≠ 0) (hloc_inj : Function.Injective loc)
    (b r : ℕ) {c e : Fin n → F} (hc : ∀ j < r, ∑ i, c i * loc i ^ (b + j) = 0) :
    (bchErrorLocator loc e).coeff 0 = 1 ∧
      (bchErrorLocator loc e).natDegree = cyclicWordWeight e ∧
      (bchErrorEvaluator loc b e = 0 ∨
        (bchErrorEvaluator loc b e).natDegree < cyclicWordWeight e) ∧
      IsCoprime (bchErrorLocator loc e) (bchErrorEvaluator loc b e) ∧
      Polynomial.X ^ r ∣
        (bchErrorLocator loc e * bchSyndromePrefix loc b r (c + e) - bchErrorEvaluator loc b e) ∧
      (∀ i : Fin n, (bchErrorLocator loc e).eval (loc i)⁻¹ = 0 ↔ e i ≠ 0) ∧
      ∀ i : Fin n, e i ≠ 0 →
        (bchErrorLocator loc e).derivative.eval (loc i)⁻¹ ≠ 0 ∧
          e i = -loc i * (loc i ^ b)⁻¹ * (bchErrorEvaluator loc b e).eval (loc i)⁻¹ *
            ((bchErrorLocator loc e).derivative.eval (loc i)⁻¹)⁻¹ := by
  exact
    ⟨bchErrorLocator_coeff_zero loc e,
      bchErrorLocator_natDegree hloc_ne e,
      bchErrorEvaluator_eq_zero_or_natDegree_lt hloc_ne b e,
      isCoprime_bchErrorLocator_bchErrorEvaluator hloc_ne hloc_inj b e,
      bch_key_equation_dvd loc b r hc,
      bchErrorLocator_eval_inv_eq_zero_iff hloc_ne hloc_inj e,
      fun i hei => bch_forney_formula hloc_ne hloc_inj b e
        (E := Finset.univ.filter fun j => e j ≠ 0) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hei⟩)⟩

/-! ### Key-equation scalar uniqueness -/

open Polynomial in
/-- For a coprime solution, every solution within the degree bounds
is a common polynomial multiple. The two bounds are independent, including when the number
of checks is odd. This algebraic form of [Roth2006], Proposition 6.1(i), uses the author's
18 March 2025 correction to (6.8). It also allows a zero candidate pair. -/
theorem keyEquation_iff_mul {r : ℕ} {S Λ Ω lam omg : F[X]}
    (hcop : IsCoprime Λ Ω)
    (hΛ : Λ.natDegree ≤ r / 2) (hΩ : Ω.degree < ↑((r + 1) / 2))
    (hkey : X ^ r ∣ Λ * S - Ω)
    (hl : lam.natDegree ≤ r / 2) (hg : omg.degree < ↑((r + 1) / 2)) :
    X ^ r ∣ lam * S - omg ↔ ∃ q : F[X], lam = Λ * q ∧ omg = Ω * q := by
  constructor
  · intro h
    have small {p q : F[X]} (hp : p.natDegree ≤ r / 2) (hq : q.degree < ↑((r + 1) / 2)) :
        (p * q).degree < ↑r := by
      refine (degree_mul_le _ _).trans_lt ?_
      calc p.degree + q.degree
          ≤ ↑(r / 2) + q.degree := add_le_add_left
            (degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hp)) _
        _ < ↑(r / 2) + ↑((r + 1) / 2) :=
          WithBot.add_lt_add_of_le_of_lt WithBot.coe_ne_bot le_rfl hq
        _ = ↑r := by rw [← Nat.cast_add, show r / 2 + (r + 1) / 2 = r by omega]
    have hcross : Λ * omg = lam * Ω := by
      apply sub_eq_zero.mp
      apply eq_zero_of_dvd_of_degree_lt (p := X ^ r)
      · rw [show Λ * omg - lam * Ω = lam * (Λ * S - Ω) - Λ * (lam * S - omg) by ring]
        exact dvd_sub (dvd_mul_of_dvd_right hkey _) (dvd_mul_of_dvd_right h _)
      · rw [degree_X_pow]
        exact (degree_sub_le _ _).trans_lt (max_lt (small hΛ hg) (small hl hΩ))
    obtain ⟨u, v, hbez⟩ := hcop
    refine ⟨u * lam + v * omg, ?_, ?_⟩
    · linear_combination -lam * hbez - v * hcross
    · linear_combination -omg * hbez + u * hcross
  · rintro ⟨q, rfl, rfl⟩
    rw [show Λ * q * S - Ω * q = (Λ * S - Ω) * q by ring]
    exact dvd_mul_of_dvd_left hkey q

private theorem sum_range_monomial_eq_zero_or_natDegree_lt (N : ℕ) (f : ℕ → F) :
    (∑ j ∈ Finset.range N, Polynomial.monomial j (f j)) = 0 ∨
      (∑ j ∈ Finset.range N, Polynomial.monomial j (f j)).natDegree < N := by
  refine degree_lt_coe_iff.mp ((Polynomial.degree_lt_iff_coeff_zero _ _).mpr fun k hk => ?_)
  rw [Polynomial.finsetSum_coeff]
  simp [Finsupp.single_apply, Nat.not_lt_of_ge hk]

open Polynomial in
/-- A prefix of `r` checks fits in `r` coefficients, including the empty prefix. -/
theorem bchSyndromePrefix_degree_lt {n : ℕ} (loc : Fin n → F) (b r : ℕ) (w : Fin n → F) :
    (bchSyndromePrefix loc b r w).degree < ↑r := by
  exact degree_lt_coe_iff.mpr
    (sum_range_monomial_eq_zero_or_natDegree_lt r (fun j => ∑ i, w i * loc i ^ (b + j)))

private theorem bch_key_eq_mul [DecidableEq F] {n : ℕ}
    (loc : Fin n → F) (hloc_ne : ∀ i : Fin n, loc i ≠ 0) (hloc_inj : Function.Injective loc)
    (b t : ℕ) {c e : Fin n → F} (hc : IsAlternantBCHWord loc b t c)
    (he : cyclicWordWeight e ≤ t) {lam omg : Polynomial F}
    (hlam_deg : lam.natDegree ≤ t) (homg_deg : omg = 0 ∨ omg.natDegree < t)
    (hkey : Polynomial.X ^ (2 * t) ∣ (lam * bchSyndromePoly loc b t (c + e) - omg)) :
    ∃ q : Polynomial F,
      lam = bchErrorLocator loc e * q ∧ omg = bchErrorEvaluator loc b e * q := by
  obtain ⟨_, hΛdeg, hΩdeg, hΛΩcop, hΛkey, _, _⟩ :=
    bch_key_equation_and_forney_formula loc hloc_ne hloc_inj b (2 * t) (c := c) (e := e)
      (fun j hj => hc ⟨j, hj⟩)
  have bound {p : Polynomial F} (hp : p = 0 ∨ p.natDegree < t) :
      p.degree < ↑((2 * t + 1) / 2) := by
    exact (degree_lt_coe_iff.mpr hp).trans_le (Nat.cast_le.mpr (by omega))
  exact (keyEquation_iff_mul hΛΩcop (by omega)
    (bound (hΩdeg.imp_right fun h => h.trans_le he)) hΛkey (by omega) (bound homg_deg)).mp hkey

/-- **Key-equation uniqueness up to nonzero scalar:** every coprime solution `(lam, omg)` of
`lam * S ≡ omg (mod X ^ (2 * t))` with `deg lam ≤ t` and `omg = 0 ∨ deg omg < t` is a
nonzero scalar multiple of `(bchErrorLocator loc e, bchErrorEvaluator loc b e)`. -/
theorem bch_key_equation_unique_up_to_unit [DecidableEq F] {n : ℕ}
    (loc : Fin n → F) (hloc_ne : ∀ i : Fin n, loc i ≠ 0) (hloc_inj : Function.Injective loc)
    (b t : ℕ) {c e : Fin n → F} (hc : IsAlternantBCHWord loc b t c)
    (he : cyclicWordWeight e ≤ t) (lam omg : Polynomial F)
    (hlam_deg : lam.natDegree ≤ t) (homg_deg : omg = 0 ∨ omg.natDegree < t)
    (hcop : IsCoprime lam omg)
    (hkey : Polynomial.X ^ (2 * t) ∣ (lam * bchSyndromePoly loc b t (c + e) - omg)) :
    lam.coeff 0 ≠ 0 ∧
      lam = Polynomial.C (lam.coeff 0) * bchErrorLocator loc e ∧
      omg = Polynomial.C (lam.coeff 0) * bchErrorEvaluator loc b e := by
  obtain ⟨q, hl, hg⟩ :=
    bch_key_eq_mul loc hloc_ne hloc_inj b t hc he hlam_deg homg_deg hkey
  have hu : IsUnit q := hcop.isUnit_of_dvd' ⟨_, hl.trans (mul_comm _ _)⟩
    ⟨_, hg.trans (mul_comm _ _)⟩
  have hq : q = Polynomial.C (lam.coeff 0) := by
    rw [hl, Polynomial.mul_coeff_zero, bchErrorLocator_coeff_zero, one_mul]
    exact Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hu)
  refine ⟨fun hz => hu.ne_zero (by rw [hq, hz, map_zero]), ?_, ?_⟩
  · rw [← hq, hl, mul_comm]
  · rw [← hq, hg, mul_comm]

/-! ### Sugiyama truncated extended Euclidean key-equation solver -/

section Sugiyama

open Polynomial PolynomialEuclid

/-- Extended Euclid on all `r` checks. Stop at the first remainder of degree below
`r / 2` (as a rational cutoff), then normalize the locator's constant coefficient.
This includes odd redundancy and the zero syndrome. -/
@[expose] noncomputable def sugiyamaKeySolvePrefix (r : ℕ) (S : F[X]) :
    RecurrencePair F :=
  let h := stopIndex (X ^ r) S ((r + 1) / 2)
  let z := row (X ^ r) S (h + 1)
  ⟨C (z.t.coeff 0)⁻¹ * z.t, C (z.t.coeff 0)⁻¹ * z.r⟩

/-- The half-degree stopping rule recovers the normalized coprime recurrence when
the locator and evaluator satisfy the separate bounds of the corrected (6.8). -/
theorem sugiyamaKeySolvePrefix_eq {r : ℕ} {S : F[X]} (hS : S.degree < ↑r)
    {P : RecurrencePair F} (hp : P.IsRecurrence S r) (hc : IsCoprime P.σ P.ω)
    (hl : P.σ.natDegree ≤ r / 2) (hg : P.ω.degree < ↑((r + 1) / 2)) :
    sugiyamaKeySolvePrefix r S = P := by
  have hab : S.degree < (X ^ r : F[X]).degree := by rwa [degree_X_pow]
  obtain ⟨c, _, hσ, hω⟩ := approximation_at_half hab hc hp.2
    (by rwa [natDegree_X_pow]) (by rwa [natDegree_X_pow])
  rw [natDegree_X_pow] at hσ hω
  have h := hp.1
  rw [hσ, coeff_C_mul] at h
  have he := eq_inv_of_mul_eq_one_left h
  exact RecurrencePair.ext (by rw [hσ, he]; rfl) (by rw [hω, he]; rfl)

/-- For an even prefix, Sugiyama's solver returns the exact locator and evaluator of
every error of weight at most `t`. -/
theorem sugiyamaKeySolve_eq_locator_evaluator [DecidableEq F] {n : ℕ}
    (loc : Fin n → F) (hloc_ne : ∀ i : Fin n, loc i ≠ 0) (hloc_inj : Function.Injective loc)
    (b t : ℕ) {c e : Fin n → F} (hc : IsAlternantBCHWord loc b t c)
    (he : cyclicWordWeight e ≤ t) :
    sugiyamaKeySolvePrefix (2 * t) (bchSyndromePoly loc b t (c + e)) =
      ⟨bchErrorLocator loc e, bchErrorEvaluator loc b e⟩ := by
  obtain ⟨h₀, hdeg, hg, hcop, hkey, _⟩ :=
    bch_key_equation_and_forney_formula loc hloc_ne hloc_inj b (2 * t) (c := c) (e := e)
      (fun j hj => hc ⟨j, hj⟩)
  apply sugiyamaKeySolvePrefix_eq (bchSyndromePrefix_degree_lt _ _ _ _) ⟨h₀, hkey⟩ hcop
  · dsimp only
    omega
  · dsimp only
    exact (degree_lt_coe_iff.mpr hg).trans_le (Nat.cast_le.mpr (by omega))

end Sugiyama

/-! ### Computable Berlekamp–Massey–Chien–Forney decoder -/

/-- **Fully computable Berlekamp–Massey–Chien–Forney decoder:** synthesizes `Λ` from the `2 * t`
syndromes via `berlekampMasseyLFSR`, computes `Ω = Λ * S mod X ^ L` and the formal derivative `Λ'`
directly on coefficients, locates all roots via Chien evaluation at `(loc i)⁻¹`, and subtracts
Forney's error magnitudes over any `[Field F] [DecidableEq F]`. -/
@[expose] def bmForneyDecode [DecidableEq F] {n : ℕ}
    (loc : Fin n → F) (b t : ℕ) (r : Fin n → F) : Fin n → F :=
  let synArr : Array F := Array.ofFn (n := 2 * t) fun j => ∑ i : Fin n, r i * loc i ^ (b + j.val)
  let syn : ℕ → F := fun j => if h : j < synArr.size then synArr[j] else 0
  let R := berlekampMasseyLFSR syn (2 * t)
  let omgArr : Array F := Array.ofFn (n := R.len) fun k =>
    ∑ j ∈ Finset.range (k.val + 1), R.conn j * syn (k.val - j)
  let omg : ℕ → F := fun k => if h : k < omgArr.size then omgArr[k] else 0
  fun i =>
    let xinv := (loc i)⁻¹
    let lamVal := ∑ j ∈ Finset.range (R.len + 1), R.conn j * xinv ^ j
    if lamVal = 0 then
      let omgVal := ∑ k ∈ Finset.range R.len, omg k * xinv ^ k
      let dlamVal := ∑ k ∈ Finset.range R.len, ((k + 1 : ℕ) : F) * R.conn (k + 1) * xinv ^ k
      r i - (-loc i * (loc i ^ b)⁻¹ * omgVal * dlamVal⁻¹)
    else
      r i

/-- The true error locator `bchErrorLocator loc e` yields an LFSR of length `cyclicWordWeight e`
that generates the `2 * t` syndrome sequence. -/
private theorem bchErrorLocator_generates_syndrome [DecidableEq F] {n : ℕ}
    (loc : Fin n → F) (hloc_ne : ∀ i : Fin n, loc i ≠ 0) (b t : ℕ)
    {c e : Fin n → F} (hc : IsAlternantBCHWord loc b t c)
    (syn : ℕ → F)
    (hS_coeff : ∀ j : ℕ,
      (bchSyndromePoly loc b t (c + e)).coeff j = if j < 2 * t then syn j else 0) :
    GeneratesSeqPrefix
      { len := cyclicWordWeight e
        conn := fun j => (bchErrorLocator loc e).coeff j
        conn_zero := bchErrorLocator_coeff_zero loc e
        conn_eq_zero_of_gt := fun _ hj =>
          Polynomial.coeff_eq_zero_of_natDegree_lt
            ((bchErrorLocator_natDegree hloc_ne e).symm ▸ hj) }
      syn (2 * t) := by
  have hΛdeg := bchErrorLocator_natDegree hloc_ne e
  have hΩdeg := bchErrorEvaluator_eq_zero_or_natDegree_lt hloc_ne b e
  have hΛkey := bch_key_equation_dvd loc b (2 * t) (e := e) (fun j hj => hc ⟨j, hj⟩)
  intro m hm_ge hm_lt
  change cyclicWordWeight e ≤ m at hm_ge
  have hkey_m := Polynomial.X_pow_dvd_iff.mp hΛkey m hm_lt
  rw [Polynomial.coeff_sub, poly_coeff_mul_eq_sum_range] at hkey_m
  have hΩ_m : (bchErrorEvaluator loc b e).coeff m = 0 :=
    hΩdeg.elim (fun h0 => by simp [h0]) fun hlt =>
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt hm_ge)
  rw [hΩ_m, sub_zero] at hkey_m
  rw [← hkey_m, lfsrDiscrepancy]
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm_ge)) fun j _ hnot => by
    dsimp only
    change j ∉ Finset.range (cyclicWordWeight e + 1) at hnot
    rw [Finset.mem_range] at hnot
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]).trans
      (Finset.sum_congr rfl fun j hj => ?_)
  have hj_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  unfold bchSyndromePoly at hS_coeff
  rw [hS_coeff (m - j), ite_eq_left (by omega)]

open Polynomial Finset in
/-- Connection polynomial in ascending coefficient order. -/
@[expose] noncomputable def LFSRConfig.connectionPoly (R : LFSRConfig F) : F[X] :=
  ∑ j ∈ range (R.len + 1), monomial j (R.conn j)

open Polynomial Finset in
theorem LFSRConfig.coeff_connectionPoly (R : LFSRConfig F) (j : ℕ) :
    R.connectionPoly.coeff j = R.conn j := by
  rw [connectionPoly, finsetSum_coeff]
  simp only [coeff_monomial_apply, sum_ite_eq, mem_range]
  exact ite_eq_left_iff.mpr fun hj => (R.conn_eq_zero_of_gt j (by omega)).symm

open Polynomial in
/-- A Berlekamp–Massey step subtracts a multiple of the shifted reference polynomial from the
connection polynomial. The multiple is zero when the discrepancy is. -/
theorem connectionPoly_bmStep [DecidableEq F] (st : BMState F) (s : ℕ → F) (m : ℕ)
    (hbal : st.cur.len + st.prev.len + st.shift ≤ m + 1) :
    (bmStep st s m).cur.connectionPoly = st.cur.connectionPoly -
      C (lfsrDiscrepancy st.cur s m * st.prevDisc⁻¹) *
        (X ^ st.shift * st.prev.connectionPoly) := by
  ext j
  simp only [LFSRConfig.coeff_connectionPoly, coeff_sub, coeff_C_mul, coeff_X_pow_mul']
  unfold bmStep
  extract_lets d newLen scale coeffs newConn nextCfg
  by_cases hz : d = 0
  · rw [ite_eq_left hz, show lfsrDiscrepancy st.cur s m = 0 from hz, zero_mul, zero_mul, sub_zero]
  rw [ite_eq_right hz]
  trans newConn j
  · split_ifs <;> rfl
  simp only [newConn, coeffs, Array.size_ofFn, Array.getElem_ofFn]
  by_cases hj : j < newLen + 1
  · rw [dite_eq_left hj, mul_ite, mul_zero]
  · rw [dite_eq_right hj, st.cur.conn_eq_zero_of_gt j (by omega), ite_eq_left (by omega),
      st.prev.conn_eq_zero_of_gt _ (by omega), mul_zero, sub_zero]

/-- The connection and evaluator polynomials assembled from `R = berlekampMasseyLFSR syn (2 * t)`
satisfy the key equation `lamR * S ≡ omgR (mod X ^ (2 * t))`. -/
private theorem bmLFSR_syndrome_solves_key_eq [DecidableEq F]
    (syn : ℕ → F) (t : ℕ) (S : Polynomial F)
    (hS_coeff : ∀ j : ℕ, S.coeff j = if j < 2 * t then syn j else 0) :
    Polynomial.X ^ (2 * t) ∣
      ((berlekampMasseyLFSR syn (2 * t)).connectionPoly * S -
        ∑ k ∈ Finset.range (berlekampMasseyLFSR syn (2 * t)).len,
          Polynomial.monomial k
            (∑ j ∈ Finset.range (k + 1),
              (berlekampMasseyLFSR syn (2 * t)).conn j * syn (k - j))) := by
  set R := berlekampMasseyLFSR syn (2 * t)
  obtain ⟨_, hBM_gen, _⟩ := berlekampMasseyLFSR_generates_and_minimal syn (2 * t)
  rw [Polynomial.X_pow_dvd_iff]
  intro m hm
  rw [Polynomial.coeff_sub, poly_coeff_mul_eq_sum_range, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range]
  rw [Finset.sum_congr rfl fun j hj => by
    have hj_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [R.coeff_connectionPoly j, hS_coeff (m - j), ite_eq_left (by omega)]]
  split_ifs with hmlt
  · exact sub_self _
  · rw [sub_zero, ← lfsrDiscrepancy_eq_sum_of_le R syn m m (Nat.le_of_not_lt hmlt)]
    exact hBM_gen m (Nat.le_of_not_lt hmlt) hm

/-- From any sequence agreeing with the first `2 * t` syndromes, Berlekamp–Massey
recovers the exact error count and the error locator as its connection polynomial. The low
coefficients of the locator–syndrome product give the error evaluator, including when no errors
occurred. -/
theorem berlekampMassey_eq_locator_evaluator [DecidableEq F] {n : ℕ}
    (loc : Fin n → F) (hloc_ne : ∀ i : Fin n, loc i ≠ 0) (hloc_inj : Function.Injective loc)
    (b t : ℕ) {c e : Fin n → F} (hc : IsAlternantBCHWord loc b t c)
    (he : cyclicWordWeight e ≤ t) {syn : ℕ → F}
    (hsyn : ∀ j < 2 * t, syn j = ∑ i, (c + e) i * loc i ^ (b + j)) :
    let R := berlekampMasseyLFSR syn (2 * t)
    R.len = cyclicWordWeight e ∧
      R.connectionPoly = bchErrorLocator loc e ∧
      (∑ k ∈ Finset.range R.len, Polynomial.monomial k
        (∑ j ∈ Finset.range (k + 1), R.conn j * syn (k - j))) = bchErrorEvaluator loc b e := by
  dsimp only
  set S := bchSyndromePoly loc b t (c + e)
  set Λ := bchErrorLocator loc e
  set R := berlekampMasseyLFSR syn (2 * t)
  have hΛdeg := bchErrorLocator_natDegree hloc_ne e
  have hS_coeff (j : ℕ) : S.coeff j = if j < 2 * t then syn j else 0 := by
    simp only [S, bchSyndromePoly, bchSyndromePrefix, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hj
    · exact (hsyn j hj).symm
    · rfl
  let Rtrue : LFSRConfig F :=
    { len := cyclicWordWeight e
      conn := fun j => Λ.coeff j
      conn_zero := bchErrorLocator_coeff_zero loc e
      conn_eq_zero_of_gt := fun _ hj => Polynomial.coeff_eq_zero_of_natDegree_lt (hΛdeg.symm ▸ hj) }
  have hRtrue_gen : GeneratesSeqPrefix Rtrue syn (2 * t) :=
    bchErrorLocator_generates_syndrome loc hloc_ne b t hc syn hS_coeff
  have hR_le : R.len ≤ cyclicWordWeight e :=
    (berlekampMasseyLFSR_generates_and_minimal syn (2 * t)).2.2 Rtrue hRtrue_gen
  have hlamR_ne : R.connectionPoly ≠ 0 := fun h0 => by
    have := R.coeff_connectionPoly 0
    rw [h0, Polynomial.coeff_zero, R.conn_zero] at this
    exact zero_ne_one this
  have hlamR_deg : R.connectionPoly.natDegree ≤ R.len :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
      rw [R.coeff_connectionPoly j, R.conn_eq_zero_of_gt j hj]
  obtain ⟨q, hl, hg⟩ := bch_key_eq_mul loc hloc_ne hloc_inj b t hc he
    (hlamR_deg.trans (hR_le.trans he))
    ((sum_range_monomial_eq_zero_or_natDegree_lt R.len _).imp_right fun h =>
      lt_of_lt_of_le h (hR_le.trans he))
    (bmLFSR_syndrome_solves_key_eq syn t S hS_coeff)
  have hwt_le_R : cyclicWordWeight e ≤ R.len :=
    (hΛdeg ▸ Polynomial.natDegree_le_of_dvd
      (show Λ ∣ R.connectionPoly from ⟨q, hl⟩) hlamR_ne).trans hlamR_deg
  have hR_len_eq : R.len = cyclicWordWeight e := le_antisymm hR_le hwt_le_R
  have hlamR_eq : R.connectionPoly = Λ := by
    have huniq := (berlekampMasseyLFSR_unique_iff syn (2 * t)).mpr (show 2 * R.len ≤ 2 * t by omega)
    ext j
    rw [R.coeff_connectionPoly j]
    exact (huniq Rtrue hR_len_eq.symm hRtrue_gen j).symm
  refine ⟨hR_len_eq, hlamR_eq, ?_⟩
  have hq : q = 1 := by
    have hn : Λ ≠ 0 := hlamR_eq ▸ hlamR_ne
    exact mul_left_cancel₀ hn (hl.symm.trans (hlamR_eq.trans (mul_one Λ).symm))
  rwa [hq, mul_one] at hg

/-- **Unconditional all-field Berlekamp–Massey–Chien–Forney unique-decoding theorem (1965/1969):**
over every field `F` (including characteristic `2`) and every starting exponent `b : ℕ`,
`bmForneyDecode` recovers every codeword `c` corrupted by any error vector `e` of Hamming weight
`≤ t`. -/
theorem bmForneyDecode_eq_of_weight_le [DecidableEq F] {n : ℕ}
    (loc : Fin n → F) (hloc_ne : ∀ i : Fin n, loc i ≠ 0) (hloc_inj : Function.Injective loc)
    (b t : ℕ) {c e : Fin n → F} (hc : IsAlternantBCHWord loc b t c)
    (he : cyclicWordWeight e ≤ t) :
    bmForneyDecode loc b t (c + e) = c := by
  set synArr : Array F :=
    Array.ofFn (n := 2 * t) fun j => ∑ i : Fin n, (c + e) i * loc i ^ (b + j.val)
  set syn : ℕ → F := fun j => if h : j < synArr.size then synArr[j] else 0
  have hsyn_lt (j : ℕ) (hj : j < 2 * t) : syn j = ∑ i : Fin n, (c + e) i * loc i ^ (b + j) := by
    simp [syn, synArr, hj]
  let R := berlekampMasseyLFSR syn (2 * t)
  obtain ⟨_, hlamR_eq, homgR_eq⟩ :=
    berlekampMassey_eq_locator_evaluator loc hloc_ne hloc_inj b t hc he hsyn_lt
  obtain ⟨_, _, _, _, _, hΛroots, hForney⟩ :=
    bch_key_equation_and_forney_formula loc hloc_ne hloc_inj b (2 * t) (c := c) (e := e)
      (fun j hj => hc ⟨j, hj⟩)
  set omgArr : Array F := Array.ofFn (n := R.len) fun k =>
    ∑ j ∈ Finset.range (k.val + 1), R.conn j * syn (k.val - j)
  ext i
  unfold bmForneyDecode
  dsimp only
  have hlamVal : (∑ j ∈ Finset.range (R.len + 1), R.conn j * (loc i)⁻¹ ^ j) =
      (bchErrorLocator loc e).eval (loc i)⁻¹ := by
    rw [← hlamR_eq, LFSRConfig.connectionPoly, Polynomial.eval_finsetSum]
    simp [R, Polynomial.eval_monomial]
  have homgVal :
      (∑ k ∈ Finset.range R.len,
        (if h : k < omgArr.size then omgArr[k] else 0) * (loc i)⁻¹ ^ k) =
        (bchErrorEvaluator loc b e).eval (loc i)⁻¹ := by
    rw [← homgR_eq, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [R, omgArr, Array.size_ofFn, Finset.mem_range.mp hk, ↓reduceDIte, Array.getElem_ofFn,
      Polynomial.eval_monomial]
  have hdlamVal :
      (∑ k ∈ Finset.range R.len, ((k + 1 : ℕ) : F) * R.conn (k + 1) * (loc i)⁻¹ ^ k) =
        (bchErrorLocator loc e).derivative.eval (loc i)⁻¹ := by
    rw [← hlamR_eq, LFSRConfig.connectionPoly, Polynomial.derivative_sum,
      Polynomial.eval_finsetSum, Finset.sum_range_succ']
    simp [R, Polynomial.eval_monomial, mul_assoc, mul_left_comm]
  change (if _ = 0 then _ else _) = c i
  rw [hlamVal, homgVal, hdlamVal]
  by_cases hei : e i = 0
  · rw [ite_eq_right fun h0 => (hΛroots i).mp h0 hei, Pi.add_apply, hei, add_zero]
  · rw [ite_eq_left ((hΛroots i).mpr hei), ← (hForney i hei).2, Pi.add_apply, add_sub_cancel_right]

end Field

end Cslib.Code.BerlekampMasseyBCHForney
