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

private theorem eval_one_sub_C_mul_X (a x : F) :
    (1 - Polynomial.C a * Polynomial.X).eval x = 1 - a * x := by
  simp

private theorem one_sub_C_mul_X_natDegree_and_ne_zero {a : F} (ha : a ≠ 0) :
    (1 - Polynomial.C a * Polynomial.X).natDegree = 1 ∧
      (1 - Polynomial.C a * Polynomial.X) ≠ 0 := by
  have hdeg1 : (1 - Polynomial.C a * Polynomial.X).natDegree = 1 := by
    apply le_antisymm
    · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        ite_eq_right (by omega : k ≠ 0), ite_eq_right (by omega : k ≠ 1), mul_zero, sub_zero]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        ite_eq_right (by decide : 1 ≠ 0), ite_eq_left rfl, mul_one, zero_sub]
      exact neg_ne_zero.mpr ha
  have hne : 1 - Polynomial.C a * Polynomial.X ≠ 0 := fun h0 => by
    rw [h0, Polynomial.natDegree_zero] at hdeg1
    exact one_ne_zero hdeg1.symm
  exact ⟨hdeg1, hne⟩

private theorem eval_sum_erase_linear_factors {n : ℕ}
    {loc : Fin n → F} (hloc_ne : ∀ i : Fin n, loc i ≠ 0) (E : Finset (Fin n))
    (f : Fin n → Polynomial F) {i : Fin n} (hi : i ∈ E) :
    (∑ j ∈ E, f j * ∏ k ∈ E.erase j, (1 - Polynomial.C (loc k) * Polynomial.X)).eval (loc i)⁻¹ =
      (f i).eval (loc i)⁻¹ * ∏ k ∈ E.erase i, (1 - loc k * (loc i)⁻¹) := by
  rw [Polynomial.eval_finsetSum, Finset.sum_eq_single i]
  · rw [Polynomial.eval_mul, Polynomial.eval_prod]
    congr 1
    exact Finset.prod_congr rfl fun k _ => eval_one_sub_C_mul_X (loc k) (loc i)⁻¹
  · intro j _ hji
    rw [Polynomial.eval_mul, Polynomial.eval_prod]
    have hzero : (∏ k ∈ E.erase j,
        (1 - Polynomial.C (loc k) * Polynomial.X).eval (loc i)⁻¹) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, hi⟩) ?_
      rw [eval_one_sub_C_mul_X, mul_inv_cancel₀ (hloc_ne i), sub_self]
    rw [hzero, mul_zero]
  · intro hnot
    exact absurd hi hnot

private theorem prod_erase_one_sub_loc_inv_ne_zero {n : ℕ} {loc : Fin n → F}
    (hloc_ne : ∀ i : Fin n, loc i ≠ 0) (hloc_inj : Function.Injective loc)
    (E : Finset (Fin n)) (i : Fin n) :
    (∏ k ∈ E.erase i, (1 - loc k * (loc i)⁻¹)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun k hk h0 => (Finset.mem_erase.mp hk).left ?_
  exact hloc_inj ((mul_inv_eq_one₀ (hloc_ne i)).mp (sub_eq_zero.mp h0).symm)

private theorem bchErrorLocator_coeff_zero [DecidableEq F] {n : ℕ}
    (loc e : Fin n → F) :
    (bchErrorLocator loc e).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  unfold bchErrorLocator bchLocatorOn
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [eval_one_sub_C_mul_X, mul_zero, sub_zero]

private theorem bchLocatorOn_natDegree {ι : Type*} {loc : ι → F} (hne : ∀ i, loc i ≠ 0)
    (E : Finset ι) : (bchLocatorOn loc E).natDegree = E.card := by
  unfold bchLocatorOn
  rw [Polynomial.natDegree_prod E _ fun i _ =>
    (one_sub_C_mul_X_natDegree_and_ne_zero (hne i)).right]
  have hsum : (∑ i ∈ E, (1 - Polynomial.C (loc i) * Polynomial.X).natDegree) = ∑ _i ∈ E, 1 :=
    Finset.sum_congr rfl fun i _ => (one_sub_C_mul_X_natDegree_and_ne_zero (hne i)).left
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_one]

private theorem bchErrorLocator_natDegree [DecidableEq F] {n : ℕ}
    {loc : Fin n → F} (hloc_ne : ∀ i : Fin n, loc i ≠ 0) (e : Fin n → F) :
    (bchErrorLocator loc e).natDegree = cyclicWordWeight e :=
  bchLocatorOn_natDegree hloc_ne _

private theorem bchEvaluatorOn_bound {n : ℕ} {loc : Fin n → F} (hne : ∀ i, loc i ≠ 0)
    (b : ℕ) (e : Fin n → F) (E : Finset (Fin n)) :
    bchEvaluatorOn loc b e E = 0 ∨ (bchEvaluatorOn loc b e E).natDegree < E.card := by
  rcases E.eq_empty_or_nonempty with rfl | h
  · left
    simp [bchEvaluatorOn]
  right
  have hle : (bchEvaluatorOn loc b e E).natDegree ≤ E.card - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le E _ fun i hi => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [bchLocatorOn_natDegree hne, Finset.card_erase_of_mem hi]
  have := Finset.card_pos.mpr h
  omega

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
    change (bchEvaluatorOn loc b e E).eval (loc i)⁻¹ ≠ 0
    rw [bchEvaluatorOn_eval_inv hloc_ne b e hi]
    have hei : e i ≠ 0 := (Finset.mem_filter.mp hi).right
    exact mul_ne_zero (mul_ne_zero hei (pow_ne_zero b (hloc_ne i)))
      (prod_erase_one_sub_loc_inv_ne_zero hloc_ne hloc_inj E i)
  set q := Ω /ₘ (Polynomial.X - Polynomial.C (loc i)⁻¹)
  set c₀ := (Ω.eval (loc i)⁻¹)⁻¹
  have hdm := Polynomial.modByMonic_add_div Ω (Polynomial.X - Polynomial.C (loc i)⁻¹)
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hdm
  have hlin : Polynomial.X - Polynomial.C (loc i)⁻¹ =
      Polynomial.C (-(loc i)⁻¹) * (1 - Polynomial.C (loc i) * Polynomial.X) := by
    calc Polynomial.X - Polynomial.C (loc i)⁻¹
        = -(Polynomial.C (loc i)⁻¹ * (1 - Polynomial.C (loc i) * Polynomial.X)) := by
            rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hloc_ne i), map_one,
              one_mul]
            ring
      _ = Polynomial.C (-(loc i)⁻¹) * (1 - Polynomial.C (loc i) * Polynomial.X) := by
            rw [map_neg]
            ring
  refine ⟨-(Polynomial.C c₀ * Polynomial.C (-(loc i)⁻¹) * q), Polynomial.C c₀, ?_⟩
  have h1 : Polynomial.C (Ω.eval (loc i)⁻¹) = Ω - (Polynomial.X - Polynomial.C (loc i)⁻¹) * q :=
    eq_sub_of_add_eq hdm
  calc -(Polynomial.C c₀ * Polynomial.C (-(loc i)⁻¹) * q) *
          (1 - Polynomial.C (loc i) * Polynomial.X) + Polynomial.C c₀ * Ω
      = Polynomial.C c₀ *
          (Ω - (Polynomial.C (-(loc i)⁻¹) * (1 - Polynomial.C (loc i) * Polynomial.X)) * q) := by
          ring
    _ = Polynomial.C c₀ * Polynomial.C (Ω.eval (loc i)⁻¹) := by rw [← hlin, ← h1]
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hev_ne, map_one]

private theorem bch_key_equation_dvd_on {n : ℕ} (loc : Fin n → F) (b r : ℕ)
    {c e : Fin n → F} (hc : ∀ j < r, ∑ i, c i * loc i ^ (b + j) = 0)
    (E : Finset (Fin n)) (cover : ∀ i, e i ≠ 0 → i ∈ E) :
    Polynomial.X ^ r ∣ (bchLocatorOn loc E * bchSyndromePrefix loc b r (c + e) -
      bchEvaluatorOn loc b e E) := by
  set Λ := bchLocatorOn loc E
  set Ω := bchEvaluatorOn loc b e E
  -- Expand the syndrome polynomial over the error support `E` as truncated geometric series.
  have hS_eq : bchSyndromePrefix loc b r (c + e) =
      ∑ i ∈ E, Polynomial.C (e i * loc i ^ b) *
        ∑ j ∈ Finset.range r, (Polynomial.C (loc i) * Polynomial.X) ^ j := by
    unfold bchSyndromePrefix
    have hsyn : ∀ j ∈ Finset.range r,
        (∑ i : Fin n, (c + e) i * loc i ^ (b + j)) = ∑ i ∈ E, e i * loc i ^ (b + j) := by
      intro j hj
      have hcj : (∑ i : Fin n, c i * loc i ^ (b + j)) = 0 := hc j (Finset.mem_range.mp hj)
      have hsplit : (∑ i : Fin n, (c + e) i * loc i ^ (b + j)) =
          (∑ i : Fin n, c i * loc i ^ (b + j)) + ∑ i : Fin n, e i * loc i ^ (b + j) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, add_mul]
      rw [hsplit, hcj, zero_add]
      symm
      refine Finset.sum_subset (Finset.subset_univ E) fun i _ hnot => ?_
      have he0 : e i = 0 := by
        by_contra hne
        exact hnot (cover i hne)
      rw [he0, zero_mul]
    calc (∑ j ∈ Finset.range r,
            Polynomial.monomial j (∑ i : Fin n, (c + e) i * loc i ^ (b + j)))
        = ∑ j ∈ Finset.range r,
            Polynomial.monomial j (∑ i ∈ E, e i * loc i ^ (b + j)) :=
          Finset.sum_congr rfl fun j hj => by rw [hsyn j hj]
      _ = ∑ j ∈ Finset.range r,
            ∑ i ∈ E, Polynomial.monomial j (e i * loc i ^ (b + j)) :=
          Finset.sum_congr rfl fun j _ => map_sum (Polynomial.monomial j) _ _
      _ = ∑ i ∈ E, ∑ j ∈ Finset.range r,
            Polynomial.monomial j (e i * loc i ^ (b + j)) := Finset.sum_comm
      _ = ∑ i ∈ E, Polynomial.C (e i * loc i ^ b) *
            ∑ j ∈ Finset.range r, (Polynomial.C (loc i) * Polynomial.X) ^ j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
            mul_assoc, ← pow_add]
  -- Multiply by `Λ` and collapse each factor via `(1 - z) * ∑_{j < r} z ^ j - 1 = -z ^ (r)`.
  rw [hS_eq]
  have hdiff :
      Λ * (∑ i ∈ E, Polynomial.C (e i * loc i ^ b) *
          ∑ j ∈ Finset.range r, (Polynomial.C (loc i) * Polynomial.X) ^ j) - Ω =
        ∑ i ∈ E, Polynomial.C (e i * loc i ^ b) *
          (∏ k ∈ E.erase i, (1 - Polynomial.C (loc k) * Polynomial.X)) *
          ((1 - Polynomial.C (loc i) * Polynomial.X) *
            (∑ j ∈ Finset.range r, (Polynomial.C (loc i) * Polynomial.X) ^ j) - 1) := by
    unfold Ω bchEvaluatorOn
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hΛ_split : Λ = (1 - Polynomial.C (loc i) * Polynomial.X) *
        ∏ k ∈ E.erase i, (1 - Polynomial.C (loc k) * Polynomial.X) := by
      unfold Λ bchLocatorOn
      exact (Finset.mul_prod_erase E (fun k => 1 - Polynomial.C (loc k) * Polynomial.X) hi).symm
    rw [hΛ_split, bchLocatorOn]
    ring
  rw [hdiff]
  refine Finset.dvd_sum fun i _ => ?_
  have hgeom :
      (1 - Polynomial.C (loc i) * Polynomial.X) *
        (∑ j ∈ Finset.range r, (Polynomial.C (loc i) * Polynomial.X) ^ j) - 1 =
      -(Polynomial.C (loc i) * Polynomial.X) ^ r := by
    rw [mul_neg_geom_sum, sub_sub_cancel_left]
  rw [hgeom, mul_pow]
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
  constructor
  · rintro ⟨k, hk, h0⟩
    rw [eval_one_sub_C_mul_X] at h0
    exact hinj ((mul_inv_eq_one₀ (hne i)).mp (sub_eq_zero.mp h0).symm) ▸ hk
  · intro hi
    refine ⟨i, hi, ?_⟩
    rw [eval_one_sub_C_mul_X, mul_inv_cancel₀ (hne i), sub_self]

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
      unfold bchLocatorOn
      rw [Polynomial.derivative_prod_finset]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hderiv_eq, eval_sum_erase_linear_factors hloc_ne E _ hi]
    simp
  have hd_ne : (bchLocatorOn loc E).derivative.eval (loc i)⁻¹ ≠ 0 := by
    rw [hderiv_eval]
    exact mul_ne_zero (neg_ne_zero.mpr (hloc_ne i)) hprod_ne
  refine ⟨hd_ne, ?_⟩
  rw [bchEvaluatorOn_eval_inv hloc_ne b e hi, hderiv_eval]
  set P : F := ∏ k ∈ E.erase i, (1 - loc k * (loc i)⁻¹)
  have hli : loc i ≠ 0 := hloc_ne i
  have hlb : loc i ^ b ≠ 0 := pow_ne_zero b hli
  calc e i = e i * (loc i * (loc i)⁻¹) * ((loc i ^ b)⁻¹ * loc i ^ b) * (P * P⁻¹) := by
          rw [mul_inv_cancel₀ hli, inv_mul_cancel₀ hlb, mul_inv_cancel₀ hprod_ne,
            mul_one, mul_one, mul_one]
    _ = -loc i * (loc i ^ b)⁻¹ * (e i * loc i ^ b * P) * -((loc i)⁻¹ * P⁻¹) := by ring
    _ = -loc i * (loc i ^ b)⁻¹ * (e i * loc i ^ b * P) * (-loc i * P)⁻¹ := by
          rw [mul_inv, inv_neg, ← neg_mul]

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
    rw [degree_X_pow]
    rcases bchEvaluatorOn_bound hne b (w - c) E with h | h
    · rw [h, degree_zero]; exact WithBot.bot_lt_coe _
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (h.trans_le size))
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
    have hcomb : Λ * omg - lam * Ω = lam * (Λ * S - Ω) - Λ * (lam * S - omg) := by ring
    rw [hcomb]
    exact dvd_sub (dvd_mul_of_dvd_right hΛ_key lam) (dvd_mul_of_dvd_right hlam_key Λ)
  have hmul_lt : ∀ p q : Polynomial F, p.natDegree ≤ t → (q = 0 ∨ q.natDegree < t) →
      p * q = 0 ∨ (p * q).natDegree < 2 * t := by
    intro p q hp hq
    rcases hq with rfl | hlt
    · exact Or.inl (mul_zero p)
    · rcases eq_or_ne p 0 with rfl | hp_ne
      · exact Or.inl (zero_mul q)
      · rcases eq_or_ne q 0 with rfl | hq_ne
        · exact Or.inl (mul_zero p)
        · right
          rw [Polynomial.natDegree_mul hp_ne hq_ne]
          omega
  have hcross_deg : Λ * omg - lam * Ω = 0 ∨ (Λ * omg - lam * Ω).natDegree < 2 * t := by
    rcases eq_or_ne (Λ * omg - lam * Ω) 0 with h0 | hne
    · exact Or.inl h0
    · right
      have h1 := hmul_lt Λ omg hΛ_deg homg_deg
      have h2 := hmul_lt lam Ω hlam_deg hΩ_deg
      have hsub_le := Polynomial.natDegree_sub_le (Λ * omg) (lam * Ω)
      rcases h1 with h10 | h1lt <;> rcases h2 with h20 | h2lt
      · exfalso
        apply hne
        rw [h10, h20, sub_self]
      · rw [h10, zero_sub, Polynomial.natDegree_neg]
        exact h2lt
      · rw [h20, sub_zero]
        exact h1lt
      · exact lt_of_le_of_lt hsub_le (max_lt h1lt h2lt)
  exact sub_eq_zero.mp (poly_eq_zero_of_X_pow_dvd_of_deg_lt hcross_dvd hcross_deg)

private theorem poly_eq_C_mul_of_mul_natDegree_zero {Λ v q : Polynomial F}
    (hΛ0 : Λ.coeff 0 = 1) (hq_deg : q.natDegree = 0) (hv : v = Λ * q) (hv_ne : v ≠ 0) :
    v.coeff 0 ≠ 0 ∧ q = Polynomial.C (v.coeff 0) ∧ v = Polynomial.C (v.coeff 0) * Λ := by
  have hq_C : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
  have hq0_eq : q.coeff 0 = v.coeff 0 := by
    have hc0 := congrArg (fun p : Polynomial F => p.coeff 0) hv
    rw [Polynomial.mul_coeff_zero, hΛ0, one_mul] at hc0
    exact hc0.symm
  have hq_eq : q = Polynomial.C (v.coeff 0) := hq0_eq ▸ hq_C
  have hv_eq : v = Polynomial.C (v.coeff 0) * Λ := by
    calc v = Λ * q := hv
      _ = Polynomial.C (v.coeff 0) * Λ := by rw [hq_eq, mul_comm]
  have hv0_ne : v.coeff 0 ≠ 0 := fun h0 => by
    rw [h0, map_zero, zero_mul] at hv_eq
    exact hv_ne hv_eq
  exact ⟨hv0_ne, hq_eq, hv_eq⟩

private theorem C_inv_mul_C_mul {c : F} (hc : c ≠ 0) (p : Polynomial F) :
    Polynomial.C c⁻¹ * (Polynomial.C c * p) = p := by
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]

private theorem sum_range_monomial_eq_zero_or_natDegree_lt (N : ℕ) (f : ℕ → F) :
    (∑ j ∈ Finset.range N, Polynomial.monomial j (f j)) = 0 ∨
      (∑ j ∈ Finset.range N, Polynomial.monomial j (f j)).natDegree < N := by
  set p : Polynomial F := ∑ j ∈ Finset.range N, Polynomial.monomial j (f j)
  rcases eq_or_ne p 0 with h0 | hne
  · exact Or.inl h0
  · right
    have hlt : p.degree < N := by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro k hk
      rw [Polynomial.finsetSum_coeff]
      simp [Finsupp.single_apply, Nat.not_lt_of_ge hk]
    exact (Polynomial.natDegree_lt_iff_degree_lt hne).mpr hlt

/-- Bundled cross-multiplication and divisibility consequences of solving the BCH key equation. -/
private structure BCHKeyEqCross [DecidableEq F] {n : ℕ}
    (loc : Fin n → F) (b t : ℕ) (c e : Fin n → F) (lam omg : Polynomial F) : Prop where
  locator_ne_zero : bchErrorLocator loc e ≠ 0
  locator_coeff_zero : (bchErrorLocator loc e).coeff 0 = 1
  locator_key_dvd : Polynomial.X ^ (2 * t) ∣
    (bchErrorLocator loc e * bchSyndromePoly loc b t (c + e) - bchErrorEvaluator loc b e)
  cross_mul_eq : bchErrorLocator loc e * omg = lam * bchErrorEvaluator loc b e
  locator_dvd : bchErrorLocator loc e ∣ lam

private theorem bch_key_eq_cross_and_dvd [DecidableEq F] {n : ℕ}
    (loc : Fin n → F) (hloc_ne : ∀ i : Fin n, loc i ≠ 0) (hloc_inj : Function.Injective loc)
    (b t : ℕ) {c e : Fin n → F} (hc : IsAlternantBCHWord loc b t c)
    (he : cyclicWordWeight e ≤ t) {lam omg : Polynomial F}
    (hlam_deg : lam.natDegree ≤ t) (homg_deg : omg = 0 ∨ omg.natDegree < t)
    (hkey : Polynomial.X ^ (2 * t) ∣ (lam * bchSyndromePoly loc b t (c + e) - omg)) :
    BCHKeyEqCross loc b t c e lam omg := by
  obtain ⟨hΛ0, hΛdeg, hΩdeg, hΛΩcop, hΛkey, _, _⟩ :=
    bch_key_equation_and_forney_formula loc hloc_ne hloc_inj b t hc he
  have hΛ_ne : bchErrorLocator loc e ≠ 0 := fun h0 => by
    rw [h0, Polynomial.coeff_zero] at hΛ0
    exact zero_ne_one hΛ0
  have hcross : bchErrorLocator loc e * omg = lam * bchErrorEvaluator loc b e :=
    key_eq_cross_mul_eq (by omega) (hΩdeg.imp_right fun h => lt_of_lt_of_le h he) hΛkey
      hlam_deg homg_deg hkey
  exact
    { locator_ne_zero := hΛ_ne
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
  set Λ := bchErrorLocator loc e
  set Ω := bchErrorEvaluator loc b e
  have hcrossData :=
    bch_key_eq_cross_and_dvd loc hloc_ne hloc_inj b t hc he hlam_deg homg_deg hkey
  have hlam_dvd_Λ : lam ∣ Λ := hcop.dvd_of_dvd_mul_right ⟨Ω, hcrossData.cross_mul_eq⟩
  rcases hcrossData.locator_dvd with ⟨q, hq⟩
  rcases hlam_dvd_Λ with ⟨q', hq'⟩
  have hqq' : q * q' = 1 := by
    have hmul : Λ * (q * q') = Λ * 1 := by
      calc Λ * (q * q') = (Λ * q) * q' := by ring
        _ = lam * q' := by rw [← hq]
        _ = Λ := hq'.symm
        _ = Λ * 1 := (mul_one Λ).symm
    exact mul_left_cancel₀ hcrossData.locator_ne_zero hmul
  have hq_deg : q.natDegree = 0 := by
    have hq_ne : q ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hqq'
      exact zero_ne_one hqq'
    have hq'_ne : q' ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hqq'
      exact zero_ne_one hqq'
    have hsum := Polynomial.natDegree_mul hq_ne hq'_ne
    rw [hqq', Polynomial.natDegree_one] at hsum
    omega
  obtain ⟨hlam0_ne, _, hlam_eq⟩ :=
    poly_eq_C_mul_of_mul_natDegree_zero hcrossData.locator_coeff_zero hq_deg hq hlam_ne
  have homg_eq : omg = Polynomial.C (lam.coeff 0) * Ω := by
    have hmul : Λ * omg = Λ * (Polynomial.C (lam.coeff 0) * Ω) := by
      calc Λ * omg = lam * Ω := hcrossData.cross_mul_eq
        _ = (Polynomial.C (lam.coeff 0) * Λ) * Ω := congrArg (· * Ω) hlam_eq
        _ = Λ * (Polynomial.C (lam.coeff 0) * Ω) := by ring
    exact mul_left_cancel₀ hcrossData.locator_ne_zero hmul
  exact ⟨hlam0_ne, hlam_eq, homg_eq⟩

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
  set rNext := rPrev % rCur
  set vNext := vPrev - q * vCur
  have hrCur_pos : rCur.natDegree ≠ 0 := by omega
  have hmod_lt : rNext.natDegree < rCur.natDegree :=
    Polynomial.natDegree_mod_lt rPrev hrCur_pos
  have hdiv_add : rCur * q + rNext = rPrev := by
    simpa only [q, rNext] using EuclideanDomain.div_add_mod rPrev rCur
  have hrCur_lt_rPrev : rCur.natDegree < rPrev.natDegree := by
    rcases hinv.rCur_lt with h0 | hlt
    · exact absurd h0 hcond.left
    · exact hlt
  have hdeg_le : rCur.degree ≤ rPrev.degree := by
    rw [Polynomial.degree_eq_natDegree hcond.left, Polynomial.degree_eq_natDegree hinv.rPrev_ne]
    exact WithBot.coe_le_coe.mpr (le_of_lt hrCur_lt_rPrev)
  have hq_ne : q ≠ 0 := mt (Polynomial.div_eq_zero_iff hcond.left).mp (not_lt_of_ge hdeg_le)
  have hq_deg : q.natDegree = rPrev.natDegree - rCur.natDegree := by
    have hdeg := Polynomial.degree_add_div hcond.left hdeg_le
    rw [Polynomial.degree_eq_natDegree hcond.left, Polynomial.degree_eq_natDegree hq_ne,
      Polynomial.degree_eq_natDegree hinv.rPrev_ne, ← Nat.cast_add, Nat.cast_inj] at hdeg
    omega
  have hqv_ne : q * vCur ≠ 0 := mul_ne_zero hq_ne hinv.vCur_ne
  have hqv_deg : (q * vCur).natDegree = q.natDegree + vCur.natDegree :=
    Polynomial.natDegree_mul hq_ne hinv.vCur_ne
  have hvPrev_lt_qv : vPrev = 0 ∨ vPrev.natDegree < (q * vCur).natDegree := by
    rcases hinv.vPrev_lt with h0 | hlt
    · exact Or.inl h0
    · right
      omega
  have hvNext_deg_ne : vNext ≠ 0 ∧ vNext.natDegree = (q * vCur).natDegree := by
    rcases hvPrev_lt_qv with h0 | hlt
    · have hv : vNext = -(q * vCur) := by simp only [vNext, h0, zero_sub]
      rw [hv, Polynomial.natDegree_neg]
      exact ⟨neg_ne_zero.mpr hqv_ne, rfl⟩
    · have hdeg : vNext.natDegree = (q * vCur).natDegree := by
        have hsub : vNext = vPrev + -(q * vCur) := sub_eq_add_neg _ _
        rw [hsub, Polynomial.natDegree_add_eq_right_of_natDegree_lt]
        · exact Polynomial.natDegree_neg _
        · rw [Polynomial.natDegree_neg]
          exact hlt
      have hne : vNext ≠ 0 := fun h0 => by
        rw [h0, Polynomial.natDegree_zero] at hdeg
        omega
      exact ⟨hne, hdeg⟩
  obtain ⟨uPrev, uCur, huPrev, huCur, hdet⟩ := hinv.exists_u
  refine
    { exists_u := ⟨uCur, uPrev - q * uCur, huCur, ?_, ?_⟩
      rPrev_ne := hcond.left
      rPrev_deg := hcond.right
      vCur_ne := hvNext_deg_ne.left
      deg_sum := by
        rw [hvNext_deg_ne.right, hqv_deg, hq_deg]
        have := hinv.deg_sum
        omega
      vPrev_lt := Or.inr (by
        rw [hvNext_deg_ne.right, hqv_deg, hq_deg]
        omega)
      rCur_lt := Or.inr hmod_lt }
  · calc (uPrev - q * uCur) * Polynomial.X ^ (2 * t) + vNext * S
        = (uPrev * Polynomial.X ^ (2 * t) + vPrev * S) -
            q * (uCur * Polynomial.X ^ (2 * t) + vCur * S) := by
          dsimp only [vNext]
          ring
      _ = rPrev - q * rCur := by rw [huPrev, huCur]
      _ = rNext := by
          rw [← hdiv_add]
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
  have hrCur_lt : rCur = 0 ∨ rCur.natDegree < t := by
    by_cases h0 : rCur = 0
    · exact Or.inl h0
    · exact Or.inr (Nat.lt_of_not_ge fun hge => hcond ⟨h0, hge⟩)
  have hvCur_le : vCur.natDegree ≤ t := by
    have := hinv.rPrev_deg
    have := hinv.deg_sum
    omega
  have hvCur_key : Polynomial.X ^ (2 * t) ∣ (vCur * S - rCur) := by
    refine ⟨-uCur, ?_⟩
    calc vCur * S - rCur = vCur * S - (uCur * Polynomial.X ^ (2 * t) + vCur * S) := by rw [huCur]
      _ = Polynomial.X ^ (2 * t) * (-uCur) := by ring
  -- Deduce that `vCur = Λ * q`, `rCur = Ω * q`, and `q ∣ uCur`, so `q` divides the unimodular det.
  have hcrossData :=
    bch_key_eq_cross_and_dvd loc hloc_ne hloc_inj b t hc he hvCur_le hrCur_lt hvCur_key
  rcases hcrossData.locator_dvd with ⟨q, hq_v⟩
  have hq_r : rCur = Ω * q := by
    have hmul : Λ * rCur = Λ * (Ω * q) := by
      rw [hcrossData.cross_mul_eq, hq_v]
      ring
    exact mul_left_cancel₀ hcrossData.locator_ne_zero hmul
  have hq_u : q ∣ uCur := by
    rcases hcrossData.locator_key_dvd with ⟨w, hw⟩
    have hX_ne : (Polynomial.X : Polynomial F) ^ (2 * t) ≠ 0 :=
      pow_ne_zero (2 * t) Polynomial.X_ne_zero
    have hmul : uCur * Polynomial.X ^ (2 * t) = (-w * q) * Polynomial.X ^ (2 * t) := by
      calc uCur * Polynomial.X ^ (2 * t) = rCur - vCur * S := eq_sub_of_add_eq huCur
        _ = Ω * q - (Λ * q) * S := by rw [hq_r, hq_v]
        _ = -(Λ * S - Ω) * q := by ring
        _ = -(Polynomial.X ^ (2 * t) * w) * q := by rw [hw]
        _ = (-w * q) * Polynomial.X ^ (2 * t) := by ring
    refine ⟨-w, ?_⟩
    rw [mul_right_cancel₀ hX_ne hmul]
    ring
  have hq_unit : q ∣ 1 := by
    have hq_v' : q ∣ vCur := ⟨Λ, by rw [hq_v, mul_comm]⟩
    have hdvd_pm : q ∣ (uPrev * vCur - uCur * vPrev) :=
      dvd_sub (dvd_mul_of_dvd_right hq_v' uPrev) (dvd_mul_of_dvd_left hq_u vPrev)
    rcases hdet with h1 | hm1
    · rwa [h1] at hdvd_pm
    · rw [hm1] at hdvd_pm
      exact dvd_neg.mp hdvd_pm
  have hq_deg : q.natDegree = 0 := by
    have hle := Polynomial.natDegree_le_of_dvd hq_unit one_ne_zero
    rw [Polynomial.natDegree_one] at hle
    omega
  obtain ⟨hv0_ne, hq_eq, hv_eq⟩ :=
    poly_eq_C_mul_of_mul_natDegree_zero hcrossData.locator_coeff_zero hq_deg hq_v hinv.vCur_ne
  have hr_eq : rCur = Polynomial.C (vCur.coeff 0) * Ω := by rw [hq_r, hq_eq, mul_comm]
  refine Prod.ext ?_ ?_
  · calc Polynomial.C (vCur.coeff 0)⁻¹ * vCur
        = Polynomial.C (vCur.coeff 0)⁻¹ * (Polynomial.C (vCur.coeff 0) * Λ) := congrArg _ hv_eq
      _ = Λ := C_inv_mul_C_mul hv0_ne Λ
  · calc Polynomial.C (vCur.coeff 0)⁻¹ * rCur
        = Polynomial.C (vCur.coeff 0)⁻¹ * (Polynomial.C (vCur.coeff 0) * Ω) := congrArg _ hr_eq
      _ = Ω := C_inv_mul_C_mul hv0_ne Ω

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
      have hmod_lt : (rPrev % rCur).natDegree < rCur.natDegree :=
        Polynomial.natDegree_mod_lt rPrev (by omega)
      exact ih (rPrev % rCur).natDegree (lt_of_lt_of_le hmod_lt hd) rCur (rPrev % rCur) vCur
        (vPrev - (rPrev / rCur) * vCur) (le_refl _) (sugInv_step ht hinv hcond)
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
    set S := bchSyndromePoly loc b t (c + e)
    have hS_lt : S = 0 ∨ S.natDegree < 2 * t :=
      sum_range_monomial_eq_zero_or_natDegree_lt (2 * t) _
    have hinit : SugInv t S (Polynomial.X ^ (2 * t)) S 0 1 :=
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
          exact hS_lt }
    exact sugiyamaLoop_spec loc hloc_ne hloc_inj b t ht hc he S.natDegree _ _ _ _ (le_refl _) hinit
  · rw [dite_eq_right ht]
    have hE0 : (Finset.univ.filter fun i : Fin n => e i ≠ 0) = ∅ :=
      Finset.card_eq_zero.mp (by
        unfold cyclicWordWeight at he
        omega)
    refine Prod.ext ?_ ?_
    · unfold bchErrorLocator bchLocatorOn
      rw [hE0, Finset.prod_empty]
    · unfold bchErrorEvaluator bchEvaluatorOn
      dsimp only
      rw [hE0, Finset.sum_empty]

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
  set Λ := bchErrorLocator loc e
  set Ω := bchErrorEvaluator loc b e
  set S := bchSyndromePoly loc b t (c + e)
  intro m hm_ge hm_lt
  change cyclicWordWeight e ≤ m at hm_ge
  have hcoeff_mul :
      (Λ * S).coeff m = ∑ j ∈ Finset.range (cyclicWordWeight e + 1), Λ.coeff j * syn (m - j) := by
    rw [poly_coeff_mul_eq_sum_range]
    symm
    have hsub :
        (∑ j ∈ Finset.range (cyclicWordWeight e + 1), Λ.coeff j * syn (m - j)) =
          ∑ j ∈ Finset.range (m + 1), Λ.coeff j * syn (m - j) := by
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm_ge)) fun j _ hnot => ?_
      have hgt : Λ.natDegree < j := by
        rw [Finset.mem_range] at hnot
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
    rw [hsub]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hS_coeff (m - j), ite_eq_left (by omega)]
  have hkey_m : (Λ * S - Ω).coeff m = 0 := Polynomial.X_pow_dvd_iff.mp hΛkey m hm_lt
  rw [Polynomial.coeff_sub, hcoeff_mul] at hkey_m
  have hΩ_m : Ω.coeff m = 0 := by
    rcases hΩdeg with h0 | hlt
    · rw [h0, Polynomial.coeff_zero]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt hm_ge)
  rw [hΩ_m, sub_zero] at hkey_m
  exact hkey_m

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
  set lamR := R.connectionPoly
  set omgFun : ℕ → F := fun k => ∑ j ∈ Finset.range (k + 1), R.conn j * syn (k - j)
  set omgR : Polynomial F := ∑ k ∈ Finset.range R.len, Polynomial.monomial k (omgFun k)
  obtain ⟨_, hBM_gen, _⟩ := berlekampMasseyLFSR_generates_and_minimal syn (2 * t)
  have hlamR_coeff : ∀ j, lamR.coeff j = R.conn j := R.coeff_connectionPoly
  rw [Polynomial.X_pow_dvd_iff]
  intro m hm
  rw [Polynomial.coeff_sub, poly_coeff_mul_eq_sum_range, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range]
  have hmul_eq : (∑ j ∈ Finset.range (m + 1), lamR.coeff j * S.coeff (m - j)) =
      ∑ j ∈ Finset.range (m + 1), R.conn j * syn (m - j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hlamR_coeff j, hS_coeff (m - j), ite_eq_left (by omega)]
  rw [hmul_eq]
  by_cases hmlt : m < R.len
  · rw [ite_eq_left hmlt]
    exact sub_self _
  · rw [ite_eq_right hmlt, sub_zero]
    have hm_ge : R.len ≤ m := Nat.le_of_not_lt hmlt
    rw [← lfsrDiscrepancy_eq_sum_of_le R syn m m hm_ge]
    exact hBM_gen m hm_ge hm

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
  set S : Polynomial F := bchSyndromePoly loc b t (c + e)
  set Λ : Polynomial F := bchErrorLocator loc e
  set Ω : Polynomial F := bchErrorEvaluator loc b e
  set R : LFSRConfig F := berlekampMasseyLFSR syn (2 * t)
  obtain ⟨hΛ0, hΛdeg, _, _, _, _, _⟩ :=
    bch_key_equation_and_forney_formula loc hloc_ne hloc_inj b t hc he
  have hS_coeff : ∀ j : ℕ, S.coeff j = if j < 2 * t then syn j else 0 := fun j => by
    unfold S bchSyndromePoly bchSyndromePrefix
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range]
    by_cases hj : j < 2 * t
    · rw [ite_eq_left hj, ite_eq_left hj, hsyn j hj]
    · rw [ite_eq_right hj, ite_eq_right hj]
  -- Prove `R` agrees identically with `(Λ, Ω)` via BM optimality + Massey uniqueness.
  let Rtrue : LFSRConfig F :=
    { len := cyclicWordWeight e
      conn := fun j => Λ.coeff j
      conn_zero := hΛ0
      conn_eq_zero_of_gt := fun j hj =>
        Polynomial.coeff_eq_zero_of_natDegree_lt (hΛdeg.symm ▸ hj) }
  have hRtrue_gen : GeneratesSeqPrefix Rtrue syn (2 * t) :=
    bchErrorLocator_generates_syndrome loc hloc_ne b t hc syn hS_coeff
  obtain ⟨_, _, hBM_min⟩ := berlekampMasseyLFSR_generates_and_minimal syn (2 * t)
  have hR_le : R.len ≤ cyclicWordWeight e := hBM_min Rtrue hRtrue_gen
  let lamR := R.connectionPoly
  let omgFun : ℕ → F := fun k => ∑ j ∈ Finset.range (k + 1), R.conn j * syn (k - j)
  let omgR : Polynomial F := ∑ k ∈ Finset.range R.len, Polynomial.monomial k (omgFun k)
  have hlamR_coeff : ∀ j, lamR.coeff j = R.conn j := R.coeff_connectionPoly
  have hlamR_key : Polynomial.X ^ (2 * t) ∣ (lamR * S - omgR) :=
    bmLFSR_syndrome_solves_key_eq syn t S hS_coeff
  have hlamR_ne : lamR ≠ 0 := fun h0 => by
    have := hlamR_coeff 0
    rw [h0, Polynomial.coeff_zero, R.conn_zero] at this
    exact zero_ne_one this
  have hlamR_deg : lamR.natDegree ≤ R.len :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
      rw [hlamR_coeff j, R.conn_eq_zero_of_gt j hj]
  have homgR_deg : omgR = 0 ∨ omgR.natDegree < R.len :=
    sum_range_monomial_eq_zero_or_natDegree_lt R.len omgFun
  have hcrossData :=
    bch_key_eq_cross_and_dvd loc hloc_ne hloc_inj b t hc he (by omega)
      (homgR_deg.imp_right fun h => lt_of_lt_of_le h (le_trans hR_le he)) hlamR_key
  have hwt_le_R : cyclicWordWeight e ≤ R.len := by
    have hle := Polynomial.natDegree_le_of_dvd hcrossData.locator_dvd hlamR_ne
    rw [hΛdeg] at hle
    omega
  have hR_len_eq : R.len = cyclicWordWeight e := le_antisymm hR_le hwt_le_R
  have hconn_eq : ∀ j : ℕ, R.conn j = Λ.coeff j := by
    have h2R : 2 * (berlekampMasseyLFSR syn (2 * t)).len ≤ 2 * t := by
      have hlen_def : (berlekampMasseyLFSR syn (2 * t)).len = R.len := rfl
      omega
    have huniq := (berlekampMasseyLFSR_unique_iff syn (2 * t)).mpr h2R
    intro j
    exact (huniq Rtrue hR_len_eq.symm hRtrue_gen j).symm
  have hlamR_eq : lamR = Λ := by
    ext j
    rw [hlamR_coeff j, hconn_eq j]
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
  have hsyn_lt : ∀ j : ℕ, j < 2 * t → syn j = ∑ i : Fin n, (c + e) i * loc i ^ (b + j) := by
    intro j hj
    have hj_lt : j < synArr.size := by
      rw [Array.size_ofFn]
      exact hj
    dsimp only [syn]
    rw [dite_eq_left hj_lt]
    dsimp only [synArr]
    rw [Array.getElem_ofFn]
  let R := berlekampMasseyLFSR syn (2 * t)
  let Λ := bchErrorLocator loc e
  let Ω := bchErrorEvaluator loc b e
  obtain ⟨_, hlamR_eq, homgR_eq⟩ :=
    berlekampMassey_eq_locator_evaluator loc hloc_ne hloc_inj b t hc he (syn := syn)
      hsyn_lt
  obtain ⟨_, _, _, _, _, hΛroots, hForney⟩ :=
    bch_key_equation_and_forney_formula loc hloc_ne hloc_inj b t hc he
  change (∑ j ∈ Finset.range (R.len + 1), Polynomial.monomial j (R.conn j)) = Λ at hlamR_eq
  -- Match the array-backed Chien/Forney evaluations against `Λ`, `Ω`, and `Λ'`.
  set omgArr : Array F := Array.ofFn (n := R.len) fun k =>
    ∑ j ∈ Finset.range (k.val + 1), R.conn j * syn (k.val - j)
  ext i
  unfold bmForneyDecode
  dsimp only
  change (if (∑ j ∈ Finset.range (R.len + 1), R.conn j * (loc i)⁻¹ ^ j) = 0 then
    (c + e) i - (-loc i * (loc i ^ b)⁻¹ *
      (∑ k ∈ Finset.range R.len,
        (if h : k < omgArr.size then omgArr[k] else 0) * (loc i)⁻¹ ^ k) *
      (∑ k ∈ Finset.range R.len, ((k + 1 : ℕ) : F) * R.conn (k + 1) * (loc i)⁻¹ ^ k)⁻¹)
    else (c + e) i) = c i
  have hlamVal : (∑ j ∈ Finset.range (R.len + 1), R.conn j * (loc i)⁻¹ ^ j) = Λ.eval (loc i)⁻¹ := by
    rw [← hlamR_eq]
    rw [Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun j _ => Polynomial.eval_monomial.symm
  have homgVal :
      (∑ k ∈ Finset.range R.len,
        (if h : k < omgArr.size then omgArr[k] else 0) * (loc i)⁻¹ ^ k) = Ω.eval (loc i)⁻¹ := by
    unfold Ω
    rw [← homgR_eq]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < omgArr.size := by
      rw [Array.size_ofFn]
      exact Finset.mem_range.mp hk
    rw [dite_eq_left hk_lt]
    dsimp only [omgArr]
    rw [Array.getElem_ofFn]
    exact Polynomial.eval_monomial.symm
  have hdlamVal :
      (∑ k ∈ Finset.range R.len, ((k + 1 : ℕ) : F) * R.conn (k + 1) * (loc i)⁻¹ ^ k) =
        Λ.derivative.eval (loc i)⁻¹ := by
    rw [← hlamR_eq]
    rw [Polynomial.derivative_sum, Polynomial.eval_finsetSum, Finset.sum_range_succ']
    have h0 : (Polynomial.monomial 0 (R.conn 0)).derivative.eval (loc i)⁻¹ = 0 := by
      simp
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.derivative_monomial, Polynomial.eval_monomial, Nat.add_sub_cancel]
    ring
  rw [hlamVal, homgVal, hdlamVal]
  by_cases hei : e i = 0
  · have hne0 : Λ.eval (loc i)⁻¹ ≠ 0 := fun h0 => (hΛroots i).mp h0 hei
    rw [ite_eq_right hne0, Pi.add_apply, hei, add_zero]
  · have h0 : Λ.eval (loc i)⁻¹ = 0 := (hΛroots i).mpr hei
    rw [ite_eq_left h0, ← (hForney i hei).right, Pi.add_apply, add_sub_cancel_right]

end Field

end Cslib.Code.BerlekampMasseyBCHForney
