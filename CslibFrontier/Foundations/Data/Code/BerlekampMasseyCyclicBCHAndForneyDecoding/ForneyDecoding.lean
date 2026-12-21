/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.BerlekampMassey
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.CyclicCodes

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-!
# BCH Key Equation, Sugiyama Euclidean Solver, and Computable BM–Chien–Forney Decoding

Purely algebraic, zero-`Real`, zero-`Complex` syndrome decoding for alternant/BCH/Reed–Solomon
codes over arbitrary fields (including characteristic `2`):

* the key equation `Λ * S ≡ Ω (mod X ^ (2 * t))`, coprimality of `(Λ, Ω)`, Chien root
  identification `Λ(loc i⁻¹) = 0 ↔ e i ≠ 0`, and Forney's characteristic-free formal-derivative
  error-magnitude formula;
* uniqueness of coprime key-equation solutions up to a nonzero scalar;
* Sugiyama's truncated extended Euclidean solver `sugiyamaKeySolve` and its exactness proof;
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
* `Cslib.Code.BerlekampMasseyBCHForney.sugiyamaLoop`,
  `Cslib.Code.BerlekampMasseyBCHForney.sugiyamaKeySolve`: truncated extended Euclidean key-equation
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
  `(Λ, Ω)` by `sugiyamaKeySolve`.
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
  `bchErrorLocator_eval_inv_eq_zero_iff`, `bch_forney_formula`), and Sugiyama's loop induction is
  split into the step preservation lemma `sugInv_step` and the termination identity
  `sugiyama_base_eq`.

## References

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
    (loc : Fin n → F) (b t : ℕ) {c e : Fin n → F} (hc : IsAlternantBCHWord loc b t c) :
    Polynomial.X ^ (2 * t) ∣
      (bchErrorLocator loc e * bchSyndromePoly loc b t (c + e) - bchErrorEvaluator loc b e) :=
  bch_key_equation_dvd_on loc b (2 * t) (fun j hj => hc ⟨j, hj⟩)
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

private theorem bchErrorLocator_eval_inv_eq_zero_iff [DecidableEq F] {n : ℕ}
    {loc : Fin n → F} (hloc_ne : ∀ i : Fin n, loc i ≠ 0) (hloc_inj : Function.Injective loc)
    (e : Fin n → F) (i : Fin n) :
    (bchErrorLocator loc e).eval (loc i)⁻¹ = 0 ↔ e i ≠ 0 := by
  rw [bchErrorLocator, bchLocatorOn_eval_inv_eq_zero_iff hloc_ne hloc_inj,
    Finset.mem_filter, and_iff_right (Finset.mem_univ i)]

private theorem bch_forney_formula {n : ℕ}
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
`CharP F 2`), for distinct nonzero locators `loc`, codeword `c`, and error `e` of weight `≤ t`,
`(Λ, Ω)` is coprime with `Λ(0) = 1`, `deg Λ = wt(e) ≤ t`, `deg Ω < wt(e)`, solves
`Λ * S ≡ Ω (mod X ^ (2 * t))`, identifies error positions via `Λ(loc i⁻¹) = 0 ↔ e i ≠ 0`, and
recovers every nonzero `e i` via `-loc i * (loc i ^ b)⁻¹ * Ω(loc i⁻¹) * (Λ'(loc i⁻¹))⁻¹`. -/
theorem bch_key_equation_and_forney_formula [DecidableEq F] {n : ℕ}
    (loc : Fin n → F) (hloc_ne : ∀ i : Fin n, loc i ≠ 0) (hloc_inj : Function.Injective loc)
    (b t : ℕ) {c e : Fin n → F} (hc : IsAlternantBCHWord loc b t c)
    (he : cyclicWordWeight e ≤ t) :
    (bchErrorLocator loc e).coeff 0 = 1 ∧
      (bchErrorLocator loc e).natDegree = cyclicWordWeight e ∧
      (bchErrorEvaluator loc b e = 0 ∨
        (bchErrorEvaluator loc b e).natDegree < cyclicWordWeight e) ∧
      IsCoprime (bchErrorLocator loc e) (bchErrorEvaluator loc b e) ∧
      Polynomial.X ^ (2 * t) ∣
        (bchErrorLocator loc e * bchSyndromePoly loc b t (c + e) - bchErrorEvaluator loc b e) ∧
      (∀ i : Fin n, (bchErrorLocator loc e).eval (loc i)⁻¹ = 0 ↔ e i ≠ 0) ∧
      ∀ i : Fin n, e i ≠ 0 →
        (bchErrorLocator loc e).derivative.eval (loc i)⁻¹ ≠ 0 ∧
          e i = -loc i * (loc i ^ b)⁻¹ * (bchErrorEvaluator loc b e).eval (loc i)⁻¹ *
            ((bchErrorLocator loc e).derivative.eval (loc i)⁻¹)⁻¹ := by
  have _ := he
  exact
    ⟨bchErrorLocator_coeff_zero loc e,
      bchErrorLocator_natDegree hloc_ne e,
      bchErrorEvaluator_eq_zero_or_natDegree_lt hloc_ne b e,
      isCoprime_bchErrorLocator_bchErrorEvaluator hloc_ne hloc_inj b e,
      bch_key_equation_dvd loc b t hc,
      bchErrorLocator_eval_inv_eq_zero_iff hloc_ne hloc_inj e,
      fun i hei => bch_forney_formula hloc_ne hloc_inj b e
        (E := Finset.univ.filter fun j => e j ≠ 0) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hei⟩)⟩

/-! ### Key-equation scalar uniqueness -/

private theorem poly_eq_zero_of_X_pow_dvd_of_deg_lt {k : ℕ}
    {p : Polynomial F} (hdvd : Polynomial.X ^ k ∣ p) (hlt : p = 0 ∨ p.natDegree < k) :
    p = 0 := by
  rcases hlt with rfl | hdeg
  · rfl
  · by_contra hne
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    rw [Polynomial.natDegree_X_pow] at hle
    omega

private theorem key_eq_cross_mul_eq {t : ℕ} {S Λ Ω lam omg : Polynomial F}
    (hΛ_deg : Λ.natDegree ≤ t) (hΩ_deg : Ω = 0 ∨ Ω.natDegree < t)
    (hΛ_key : Polynomial.X ^ (2 * t) ∣ (Λ * S - Ω))
    (hlam_deg : lam.natDegree ≤ t) (homg_deg : omg = 0 ∨ omg.natDegree < t)
    (hlam_key : Polynomial.X ^ (2 * t) ∣ (lam * S - omg)) :
    Λ * omg = lam * Ω := by
  have hcross_dvd : Polynomial.X ^ (2 * t) ∣ (Λ * omg - lam * Ω) := by
    rw [show Λ * omg - lam * Ω = lam * (Λ * S - Ω) - Λ * (lam * S - omg) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hΛ_key lam) (dvd_mul_of_dvd_right hlam_key Λ)
  have hmul : ∀ {p q : Polynomial F}, p.natDegree ≤ t → q.degree < t →
      (p * q).degree < ((2 * t : ℕ) : WithBot ℕ) := fun {p q} hp hq => by
    rcases eq_or_ne (p * q) 0 with h0 | hne
    · rw [h0, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · have ⟨hp0, hq0⟩ := mul_ne_zero_iff.mp hne
      rw [Polynomial.degree_eq_natDegree hne, Polynomial.natDegree_mul hp0 hq0]
      have hq' := (degree_lt_coe_iff.mp hq).resolve_left hq0
      exact WithBot.coe_lt_coe.mpr (show p.natDegree + q.natDegree < 2 * t by omega)
  have hcross_deg : (Λ * omg - lam * Ω).degree < ((2 * t : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_sub_le _ _).trans_lt
      (max_lt (hmul hΛ_deg (degree_lt_coe_iff.mpr homg_deg))
        (hmul hlam_deg (degree_lt_coe_iff.mpr hΩ_deg)))
  exact sub_eq_zero.mp (poly_eq_zero_of_X_pow_dvd_of_deg_lt hcross_dvd
    (degree_lt_coe_iff.mp hcross_deg))

private theorem C_inv_mul_C_mul {c : F} (hc : c ≠ 0) (p : Polynomial F) :
    Polynomial.C c⁻¹ * (Polynomial.C c * p) = p := by
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]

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

/-- Bundled cross-multiplication and divisibility consequences of solving the BCH key equation. -/
private structure BCHKeyEqCross [DecidableEq F] {n : ℕ}
    (loc : Fin n → F) (b t : ℕ) (c e : Fin n → F) (lam omg : Polynomial F) : Prop where
  locator_ne_zero : bchErrorLocator loc e ≠ 0
  locator_coeff_zero : (bchErrorLocator loc e).coeff 0 = 1
  locator_key_dvd : Polynomial.X ^ (2 * t) ∣
    (bchErrorLocator loc e * bchSyndromePoly loc b t (c + e) - bchErrorEvaluator loc b e)
  cross_mul_eq : bchErrorLocator loc e * omg = lam * bchErrorEvaluator loc b e
  locator_dvd : bchErrorLocator loc e ∣ lam

private theorem BCHKeyEqCross.eq_C_mul_of_dvd_one [DecidableEq F] {n : ℕ}
    {loc : Fin n → F} {b t : ℕ} {c e : Fin n → F} {v r q : Polynomial F}
    (h : BCHKeyEqCross loc b t c e v r) (hv_ne : v ≠ 0)
    (hv : v = bchErrorLocator loc e * q) (hq : q ∣ 1) :
    v.coeff 0 ≠ 0 ∧ v = Polynomial.C (v.coeff 0) * bchErrorLocator loc e ∧
      r = Polynomial.C (v.coeff 0) * bchErrorEvaluator loc b e := by
  set c0 := v.coeff 0
  have hq_deg : q.natDegree = 0 :=
    Nat.eq_zero_of_le_zero (by simpa using Polynomial.natDegree_le_of_dvd hq one_ne_zero)
  have hq0 : q.coeff 0 = c0 := by
    have hc0 := congrArg (fun p : Polynomial F => p.coeff 0) hv
    rw [Polynomial.mul_coeff_zero, h.locator_coeff_zero, one_mul] at hc0
    exact hc0.symm
  have hv_eq : v = Polynomial.C c0 * bchErrorLocator loc e := by
    rw [hv, Polynomial.eq_C_of_natDegree_eq_zero hq_deg, hq0, mul_comm]
  have hv0_ne : c0 ≠ 0 := fun h0 => hv_ne (by simp [hv_eq, h0])
  have hr_eq : r = Polynomial.C c0 * bchErrorEvaluator loc b e := by
    refine mul_left_cancel₀ h.locator_ne_zero ?_
    rw [h.cross_mul_eq, hv_eq]
    ring
  exact ⟨hv0_ne, hv_eq, hr_eq⟩

private theorem bch_key_eq_cross_and_dvd [DecidableEq F] {n : ℕ}
    (loc : Fin n → F) (hloc_ne : ∀ i : Fin n, loc i ≠ 0) (hloc_inj : Function.Injective loc)
    (b t : ℕ) {c e : Fin n → F} (hc : IsAlternantBCHWord loc b t c)
    (he : cyclicWordWeight e ≤ t) {lam omg : Polynomial F}
    (hlam_deg : lam.natDegree ≤ t) (homg_deg : omg = 0 ∨ omg.natDegree < t)
    (hkey : Polynomial.X ^ (2 * t) ∣ (lam * bchSyndromePoly loc b t (c + e) - omg)) :
    BCHKeyEqCross loc b t c e lam omg := by
  obtain ⟨hΛ0, hΛdeg, hΩdeg, hΛΩcop, hΛkey, _, _⟩ :=
    bch_key_equation_and_forney_formula loc hloc_ne hloc_inj b t hc he
  have hcross : bchErrorLocator loc e * omg = lam * bchErrorEvaluator loc b e :=
    key_eq_cross_mul_eq (by omega) (hΩdeg.imp_right fun h => lt_of_lt_of_le h he) hΛkey
      hlam_deg homg_deg hkey
  exact
    { locator_ne_zero := fun h0 => by simp [h0] at hΛ0
      locator_coeff_zero := hΛ0
      locator_key_dvd := hΛkey
      cross_mul_eq := hcross
      locator_dvd := hΛΩcop.dvd_of_dvd_mul_right ⟨omg, hcross.symm⟩ }

/-- **Key-equation uniqueness up to nonzero scalar:** every coprime solution `(lam, omg)` of
`lam * S ≡ omg (mod X ^ (2 * t))` with `lam ≠ 0`, `deg lam ≤ t`, and `omg = 0 ∨ deg omg < t` is a
nonzero scalar multiple of `(bchErrorLocator loc e, bchErrorEvaluator loc b e)`. -/
theorem bch_key_equation_unique_up_to_unit [DecidableEq F] {n : ℕ}
    (loc : Fin n → F) (hloc_ne : ∀ i : Fin n, loc i ≠ 0) (hloc_inj : Function.Injective loc)
    (b t : ℕ) {c e : Fin n → F} (hc : IsAlternantBCHWord loc b t c)
    (he : cyclicWordWeight e ≤ t) (lam omg : Polynomial F) (hlam_ne : lam ≠ 0)
    (hlam_deg : lam.natDegree ≤ t) (homg_deg : omg = 0 ∨ omg.natDegree < t)
    (hcop : IsCoprime lam omg)
    (hkey : Polynomial.X ^ (2 * t) ∣ (lam * bchSyndromePoly loc b t (c + e) - omg)) :
    lam.coeff 0 ≠ 0 ∧
      lam = Polynomial.C (lam.coeff 0) * bchErrorLocator loc e ∧
      omg = Polynomial.C (lam.coeff 0) * bchErrorEvaluator loc b e := by
  have hcrossData :=
    bch_key_eq_cross_and_dvd loc hloc_ne hloc_inj b t hc he hlam_deg homg_deg hkey
  rcases hcrossData.locator_dvd with ⟨q, hq⟩
  rcases hcop.dvd_of_dvd_mul_right ⟨bchErrorEvaluator loc b e, hcrossData.cross_mul_eq⟩ with
    ⟨q', hq'⟩
  have hqq' : q * q' = 1 := mul_left_cancel₀ hcrossData.locator_ne_zero
    (by rw [← mul_assoc, ← hq, ← hq', mul_one])
  exact hcrossData.eq_C_mul_of_dvd_one hlam_ne hq ⟨q', hqq'.symm⟩

/-! ### Sugiyama truncated extended Euclidean key-equation solver -/

/-- Inner loop of Sugiyama's truncated extended Euclidean algorithm on `Polynomial F` (`1 ≤ t`),
halting at the first remainder `rCur` of degree `< t`. -/
@[expose] noncomputable def sugiyamaLoop [DecidableEq F] {t : ℕ}
    (ht : 1 ≤ t) (rPrev rCur vPrev vCur : Polynomial F) : Polynomial F × Polynomial F :=
  if _h : rCur ≠ 0 ∧ t ≤ rCur.natDegree then
    let q := rPrev / rCur
    sugiyamaLoop ht rCur (rPrev % rCur) vCur (vPrev - q * vCur)
  else
    (Polynomial.C (vCur.coeff 0)⁻¹ * vCur, Polynomial.C (vCur.coeff 0)⁻¹ * rCur)
termination_by rCur.natDegree
decreasing_by
  exact Polynomial.natDegree_mod_lt rPrev
    (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans ht _h.right)))

/-- **Sugiyama–Kasahara–Hirasawa–Namekawa (1975) key-equation solver:** runs truncated extended
Euclidean division on `(X ^ (2 * t), S(X))` to recover `(Λ, Ω)`. -/
@[expose] noncomputable def sugiyamaKeySolve [DecidableEq F]
    (t : ℕ) (S : Polynomial F) : Polynomial F × Polynomial F :=
  if ht : 1 ≤ t then sugiyamaLoop ht (Polynomial.X ^ (2 * t)) S 0 1 else (1, 0)

/-- Loop invariant for Sugiyama's truncated extended Euclidean algorithm. -/
private structure SugInv (t : ℕ) (S rPrev rCur vPrev vCur : Polynomial F) : Prop where
  exists_u : ∃ uPrev uCur : Polynomial F,
    uPrev * Polynomial.X ^ (2 * t) + vPrev * S = rPrev ∧
    uCur * Polynomial.X ^ (2 * t) + vCur * S = rCur ∧
    (uPrev * vCur - uCur * vPrev = 1 ∨ uPrev * vCur - uCur * vPrev = -1)
  rPrev_ne : rPrev ≠ 0
  rPrev_deg : t ≤ rPrev.natDegree
  vCur_ne : vCur ≠ 0
  deg_sum : vCur.natDegree + rPrev.natDegree = 2 * t
  vPrev_lt : vPrev = 0 ∨ vPrev.natDegree < vCur.natDegree
  rCur_lt : rCur = 0 ∨ rCur.natDegree < rPrev.natDegree

/-- One Euclidean division step preserves `SugInv`. -/
private theorem sugInv_step {t : ℕ} (ht : 1 ≤ t) {S rPrev rCur vPrev vCur : Polynomial F}
    (hinv : SugInv t S rPrev rCur vPrev vCur) (hcond : rCur ≠ 0 ∧ t ≤ rCur.natDegree) :
    SugInv t S rCur (rPrev % rCur) vCur (vPrev - (rPrev / rCur) * vCur) := by
  set q := rPrev / rCur
  set vNext := vPrev - q * vCur
  have hrCur_lt : rCur.natDegree < rPrev.natDegree := hinv.rCur_lt.resolve_left hcond.1
  have hdeg_le : rCur.degree ≤ rPrev.degree := by
    rw [Polynomial.degree_eq_natDegree hcond.1, Polynomial.degree_eq_natDegree hinv.rPrev_ne]
    exact WithBot.coe_le_coe.mpr hrCur_lt.le
  have hq_ne : q ≠ 0 := mt (Polynomial.div_eq_zero_iff hcond.1).mp (not_lt_of_ge hdeg_le)
  have hq_deg : q.natDegree = rPrev.natDegree - rCur.natDegree := by
    have hdeg := Polynomial.degree_add_div hcond.1 hdeg_le
    rw [Polynomial.degree_eq_natDegree hcond.1, Polynomial.degree_eq_natDegree hq_ne,
      Polynomial.degree_eq_natDegree hinv.rPrev_ne, ← Nat.cast_add, Nat.cast_inj] at hdeg
    omega
  have hqv_ne : q * vCur ≠ 0 := mul_ne_zero hq_ne hinv.vCur_ne
  have hqv_deg : (q * vCur).natDegree = q.natDegree + vCur.natDegree :=
    Polynomial.natDegree_mul hq_ne hinv.vCur_ne
  have hvPrev_lt : vPrev.degree < (-(q * vCur)).degree := by
    rw [Polynomial.degree_neg, Polynomial.degree_eq_natDegree hqv_ne, degree_lt_coe_iff]
    exact hinv.vPrev_lt.imp_right fun hlt => by omega
  have hvNext_deg_eq : vNext.degree = (q * vCur).degree := by
    rw [show vNext = vPrev + -(q * vCur) from sub_eq_add_neg _ _,
      Polynomial.degree_add_eq_right_of_degree_lt hvPrev_lt, Polynomial.degree_neg]
  have hvNext_ne : vNext ≠ 0 := fun h0 => by
    rw [h0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hqv_ne] at hvNext_deg_eq
    exact WithBot.bot_ne_coe hvNext_deg_eq
  have hvNext_deg : vNext.natDegree = (q * vCur).natDegree := by
    rw [Polynomial.degree_eq_natDegree hvNext_ne, Polynomial.degree_eq_natDegree hqv_ne]
      at hvNext_deg_eq
    exact WithBot.coe_inj.mp hvNext_deg_eq
  obtain ⟨uPrev, uCur, huPrev, huCur, hdet⟩ := hinv.exists_u
  refine
    { exists_u := ⟨uCur, uPrev - q * uCur, huCur, ?_, ?_⟩
      rPrev_ne := hcond.1
      rPrev_deg := hcond.2
      vCur_ne := hvNext_ne
      deg_sum := by
        have := hinv.deg_sum
        omega
      vPrev_lt := Or.inr (by omega)
      rCur_lt := Or.inr (Polynomial.natDegree_mod_lt rPrev (by omega)) }
  · have hdiv : rPrev % rCur = rPrev - rCur * q :=
      eq_sub_of_add_eq' (EuclideanDomain.div_add_mod rPrev rCur)
    rw [hdiv, ← huPrev, ← huCur]
    dsimp only [vNext]
    ring
  · have hflip : uCur * vNext - (uPrev - q * uCur) * vCur = -(uPrev * vCur - uCur * vPrev) := by
      dsimp only [vNext]
      ring
    rw [hflip]
    rcases hdet with h1 | hm1
    · exact Or.inr (by rw [h1])
    · exact Or.inl (by rw [hm1, neg_neg])

/-- When Sugiyama's loop halts (`rCur = 0` or `deg rCur < t`), normalizing `(vCur, rCur)` by
`(vCur.coeff 0)⁻¹` yields `(bchErrorLocator loc e, bchErrorEvaluator loc b e)`. -/
private theorem sugiyama_base_eq [DecidableEq F] {n : ℕ}
    (loc : Fin n → F) (hloc_ne : ∀ i : Fin n, loc i ≠ 0) (hloc_inj : Function.Injective loc)
    (b t : ℕ) {c e : Fin n → F} (hc : IsAlternantBCHWord loc b t c)
    (he : cyclicWordWeight e ≤ t) {rPrev rCur vPrev vCur : Polynomial F}
    (hinv : SugInv t (bchSyndromePoly loc b t (c + e)) rPrev rCur vPrev vCur)
    (hcond : ¬ (rCur ≠ 0 ∧ t ≤ rCur.natDegree)) :
    (Polynomial.C (vCur.coeff 0)⁻¹ * vCur, Polynomial.C (vCur.coeff 0)⁻¹ * rCur) =
      (bchErrorLocator loc e, bchErrorEvaluator loc b e) := by
  set S := bchSyndromePoly loc b t (c + e)
  set Λ := bchErrorLocator loc e
  set Ω := bchErrorEvaluator loc b e
  obtain ⟨uPrev, uCur, _, huCur, hdet⟩ := hinv.exists_u
  have hrCur_lt : rCur = 0 ∨ rCur.natDegree < t :=
    (em (rCur = 0)).imp_right fun h0 => Nat.lt_of_not_ge fun hge => hcond ⟨h0, hge⟩
  have hvCur_le : vCur.natDegree ≤ t := by
    have := hinv.rPrev_deg
    have := hinv.deg_sum
    omega
  have hvCur_key : Polynomial.X ^ (2 * t) ∣ (vCur * S - rCur) := by
    refine ⟨-uCur, ?_⟩
    rw [← huCur]
    ring
  have hcrossData :=
    bch_key_eq_cross_and_dvd loc hloc_ne hloc_inj b t hc he hvCur_le hrCur_lt hvCur_key
  rcases hcrossData.locator_dvd with ⟨q, hq_v⟩
  have hq_r : rCur = Ω * q := by
    refine mul_left_cancel₀ hcrossData.locator_ne_zero ?_
    rw [hcrossData.cross_mul_eq, hq_v]
    ring
  have hq_u : q ∣ uCur := by
    rcases hcrossData.locator_key_dvd with ⟨w, hw⟩
    refine ⟨-w, mul_right_cancel₀ (pow_ne_zero (2 * t) Polynomial.X_ne_zero) ?_⟩
    have h1 := eq_sub_of_add_eq huCur
    rw [hq_r, hq_v, show Ω * q - Λ * q * S = -(Λ * S - Ω) * q by ring, hw] at h1
    rw [h1]
    ring
  have hq_unit : q ∣ 1 := by
    have hdvd_pm : q ∣ (uPrev * vCur - uCur * vPrev) :=
      dvd_sub (dvd_mul_of_dvd_right ⟨Λ, by rw [hq_v, mul_comm]⟩ uPrev)
        (dvd_mul_of_dvd_left hq_u vPrev)
    rcases hdet with h1 | hm1
    · rwa [h1] at hdvd_pm
    · exact dvd_neg.mp (hm1 ▸ hdvd_pm)
  obtain ⟨hv0_ne, hv_eq, hr_eq⟩ := hcrossData.eq_C_mul_of_dvd_one hinv.vCur_ne hq_v hq_unit
  set c0 := vCur.coeff 0
  exact Prod.ext (by rw [hv_eq, C_inv_mul_C_mul hv0_ne]) (by rw [hr_eq, C_inv_mul_C_mul hv0_ne])

private theorem sugiyamaLoop_spec [DecidableEq F] {n : ℕ}
    (loc : Fin n → F) (hloc_ne : ∀ i : Fin n, loc i ≠ 0) (hloc_inj : Function.Injective loc)
    (b t : ℕ) (ht : 1 ≤ t) {c e : Fin n → F} (hc : IsAlternantBCHWord loc b t c)
    (he : cyclicWordWeight e ≤ t) :
    ∀ (d : ℕ) (rPrev rCur vPrev vCur : Polynomial F), rCur.natDegree ≤ d →
      SugInv t (bchSyndromePoly loc b t (c + e)) rPrev rCur vPrev vCur →
      sugiyamaLoop ht rPrev rCur vPrev vCur =
        (bchErrorLocator loc e, bchErrorEvaluator loc b e) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro rPrev rCur vPrev vCur hd hinv
    rw [sugiyamaLoop]
    by_cases hcond : rCur ≠ 0 ∧ t ≤ rCur.natDegree
    · rw [dite_eq_left hcond]
      exact ih _ (lt_of_lt_of_le (Polynomial.natDegree_mod_lt rPrev (by omega)) hd) _ _ _ _
        le_rfl (sugInv_step ht hinv hcond)
    · rw [dite_eq_right hcond]
      exact sugiyama_base_eq loc hloc_ne hloc_inj b t hc he hinv hcond

/-- **Sugiyama correctness theorem (1975):** for every received word `c + e` with `wt(e) ≤ t`,
`sugiyamaKeySolve` returns the exact pair `(bchErrorLocator loc e, bchErrorEvaluator loc b e)`. -/
theorem sugiyamaKeySolve_eq_locator_evaluator [DecidableEq F] {n : ℕ}
    (loc : Fin n → F) (hloc_ne : ∀ i : Fin n, loc i ≠ 0) (hloc_inj : Function.Injective loc)
    (b t : ℕ) {c e : Fin n → F} (hc : IsAlternantBCHWord loc b t c)
    (he : cyclicWordWeight e ≤ t) :
    sugiyamaKeySolve t (bchSyndromePoly loc b t (c + e)) =
      (bchErrorLocator loc e, bchErrorEvaluator loc b e) := by
  unfold sugiyamaKeySolve
  by_cases ht : 1 ≤ t
  · rw [dite_eq_left ht]
    exact sugiyamaLoop_spec loc hloc_ne hloc_inj b t ht hc he _ _ _ _ _ le_rfl
      { exists_u := ⟨1, 0, by ring, by ring, Or.inl (by ring)⟩
        rPrev_ne := pow_ne_zero (2 * t) Polynomial.X_ne_zero
        rPrev_deg := by
          rw [Polynomial.natDegree_X_pow]
          omega
        vCur_ne := one_ne_zero
        deg_sum := by rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow, zero_add]
        vPrev_lt := Or.inl rfl
        rCur_lt := by
          rw [Polynomial.natDegree_X_pow]
          exact sum_range_monomial_eq_zero_or_natDegree_lt (2 * t) _ }
  · rw [dite_eq_right ht]
    have hE0 : (Finset.univ.filter fun i : Fin n => e i ≠ 0) = ∅ := by
      refine Finset.card_eq_zero.mp ?_
      unfold cyclicWordWeight at he
      omega
    simp [bchErrorLocator, bchLocatorOn, bchErrorEvaluator, bchEvaluatorOn, hE0]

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
  have hΛkey := bch_key_equation_dvd loc b t (e := e) hc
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
  have hcrossData := bch_key_eq_cross_and_dvd loc hloc_ne hloc_inj b t hc he
    (hlamR_deg.trans (hR_le.trans he))
    ((sum_range_monomial_eq_zero_or_natDegree_lt R.len _).imp_right fun h =>
      lt_of_lt_of_le h (hR_le.trans he))
    (bmLFSR_syndrome_solves_key_eq syn t S hS_coeff)
  have hwt_le_R : cyclicWordWeight e ≤ R.len :=
    (hΛdeg ▸ Polynomial.natDegree_le_of_dvd hcrossData.locator_dvd hlamR_ne).trans hlamR_deg
  have hR_len_eq : R.len = cyclicWordWeight e := le_antisymm hR_le hwt_le_R
  have hlamR_eq : R.connectionPoly = Λ := by
    have huniq := (berlekampMasseyLFSR_unique_iff syn (2 * t)).mpr (show 2 * R.len ≤ 2 * t by omega)
    ext j
    rw [R.coeff_connectionPoly j]
    exact (huniq Rtrue hR_len_eq.symm hRtrue_gen j).symm
  refine ⟨hR_len_eq, hlamR_eq, ?_⟩
  have hcross := hcrossData.cross_mul_eq
  rw [hlamR_eq] at hcross
  exact mul_left_cancel₀ hcrossData.locator_ne_zero hcross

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
    bch_key_equation_and_forney_formula loc hloc_ne hloc_inj b t hc he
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
