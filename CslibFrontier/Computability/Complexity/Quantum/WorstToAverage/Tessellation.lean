/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.LowWeightChevalleyWarning
import CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov.QuadraticVariety
import CslibFrontier.Foundations.Data.MvPolynomial.ShiftDerivatives
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sparse-Shift Tessellation and Quadratic Shifting (TR26-360 §6)

This module formalizes Section 6 of Castro-Silva, Golovnev, Gur, and Wolf (*A Quadratic Bogolyubov
Theorem and Quantum Worst-Case to Average-Case Reductions*, ECCC TR26-360 / arXiv:2612.09000):

1. **Restricted zero-locus density (`restricted_zeroLocus_density_ge`, Corollary 6.2 /
   `cor:density`):** applying Warning's second theorem
   (`Cslib.ForMathlib.MvPolynomial.pow_sub_le_card_solutions_zmod` from `LowWeightChevalleyWarning`)
   to the
   variable restriction `p_i|_S` shows that any nonempty zero locus `Z_S(p_1, …, p_r)` of
   degree-`≤ d` polynomials over `ZMod q` (`q` prime) has density at least `q ^ (-d * r)` in
   `(S → ZMod q)`.
2. **Support-shrinking Chernoff bound (`support_gt_prob_le_exp`, `support_gt_prob_le_inv_pow`):**
   for uniform `y ∈ (S → ZMod q)`, the probability that `|supp(y)| > (1 - 1 / (2 q)) |S|` is at
   most `exp (-|S| / (12 q ^ 2))`, and at most `q ^ (-(d * r + 1))` whenever `|S| ≥ 20 d r q ^ 3`.
3. **Sparse-shift tessellation analysis (`tessellation_round_good_prob_ge`,
   `tessellation_rounds_bound`, `tessellation_success_prob_ge`,
   `exists_sparse_shift_in_zeroLocus`, Theorem 6.3 / `thm:tessellation`, Algorithm 3):**
   reusing `MvPolynomial.shift` and `MvPolynomial.totalDegree_shift_le`, proves the per-round
   success probability `≥ q ^ (-(d * r + 1))`, round count `< 2 q log n`, union-bound success
   probability `≥ 3 / 4`, and existential sparse-shift guarantee `x + s ∈ Z(p_1, …, p_r)` with
   `|supp(s)| < 20 d r q ^ 3` (when `d * r ≥ 1`).
4. **Quadratic shift recovery (`QuadMap`, `QuadMap.shiftRecover_eq`,
   `QuadMap.shiftRecover_eq_sum_supp`, `QuadMap.boolAlgDeg_eval_le_two`,
   `QuadMap.seven_point_recovery`, Lemma 6.4 / `lem:shifting`):**
   for `Q_i(x) = xᵀ A_i x + ℓ_i ⬝ᵥ x + c_i`, exact recovery
   `Q_i(x) = Q_i(x + s) - xᵀ A_i s - sᵀ A_i (x + s) - ℓ_i ⬝ᵥ s` (fixing the spurious extra `- c_i`
   in `main.tex` line 1924, matching Algorithm 4 line 2019), expressed as a sparse sum over
   `coordSupp s` with `O(d n^2)` arithmetic cost when `|supp(s)| ≤ d`.

## Main definitions

* `Cslib.Complexity.Quantum.WorstToAverage.coordSupp`: support `{i | x i ≠ 0}` of a vector.
* `Cslib.Complexity.Quantum.WorstToAverage.zeroLocus`, `restrictedZeroLocus`, `embedSub`:
  zero locus and variable zero-extension for multivariate polynomial families over `ZMod q`.
* `Cslib.Complexity.Quantum.WorstToAverage.QuadMap`, `QuadMap.eval`, `QuadMap.shiftRecover`:
  explicit quadratic map `Q : R^n → R^n` and sparse-shift recovery formula.

## Main results

* `restricted_zeroLocus_density_ge` (Corollary 6.2 / `cor:density`).
* `support_gt_prob_le_exp`, `support_gt_prob_le_inv_pow` (Chernoff bound on support size).
* `tessellation_round_good_prob_ge`, `tessellation_rounds_bound`,
  `tessellation_success_prob_ge`, `exists_sparse_shift_in_zeroLocus` (Theorem 6.3 /
  `thm:tessellation`).
* `QuadMap.shiftRecover_eq`, `QuadMap.shiftRecover_eq_sum_supp`,
  `QuadMap.boolAlgDeg_eval_le_two`, `QuadMap.seven_point_recovery` (Lemma 6.4 / `lem:shifting`).

## References

* D. Castro-Silva, A. Golovnev, T. Gur, and J. Wolf, *A Quadratic Bogolyubov Theorem and Quantum
  Worst-Case to Average-Case Reductions*, ECCC TR26-360 / arXiv:2612.09000 (Dec 2026), §6.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.Complexity.Quantum.WorstToAverage

open Finset Matrix
open Cslib.BooleanAnalysis.DicksonBent
open Cslib.ForMathlib.MvPolynomial (pow_sub_le_card_solutions_zmod)
open scoped BigOperators

/-! ### Supports, variable restriction, and zero loci -/

/-- Support `{i | x i ≠ 0}` of a vector `x : Fin n → R`. -/
@[expose] def coordSupp {n : ℕ} {R : Type*} [Zero R] [DecidableEq R] (x : Fin n → R) :
    Finset (Fin n) :=
  univ.filter fun i => x i ≠ 0

/-- Membership in `coordSupp`. -/
@[simp, scoped grind =]
theorem mem_coordSupp {n : ℕ} {R : Type*} [Zero R] [DecidableEq R] (x : Fin n → R) (i : Fin n) :
    i ∈ coordSupp x ↔ x i ≠ 0 := by
  simp [coordSupp]

/-- Support of the zero vector is empty. -/
@[simp, scoped grind =]
theorem coordSupp_zero {n : ℕ} {R : Type*} [Zero R] [DecidableEq R] :
    coordSupp (0 : Fin n → R) = ∅ := by
  ext i; simp

/-- Support cardinality is bounded by ambient dimension. -/
theorem card_coordSupp_le {n : ℕ} {R : Type*} [Zero R] [DecidableEq R] (x : Fin n → R) :
    (coordSupp x).card ≤ n := by
  simpa using (Finset.card_le_univ (coordSupp x))

scoped grind_pattern card_coordSupp_le => (coordSupp x).card

/-- Zero-extension of a vector `y : S → R` supported on `S ⊆ Fin n` to `Fin n → R`. -/
@[expose] def embedSub {n : ℕ} {R : Type*} [Zero R] (S : Finset (Fin n)) (y : S → R) :
    Fin n → R :=
  fun i => if h : i ∈ S then y ⟨i, h⟩ else 0

/-- Evaluation of `embedSub` inside `S`. -/
@[simp, scoped grind =]
theorem embedSub_of_mem {n : ℕ} {R : Type*} [Zero R] (S : Finset (Fin n)) (y : S → R)
    {i : Fin n} (hi : i ∈ S) : embedSub S y i = y ⟨i, hi⟩ :=
  dite_eq_left hi

/-- Evaluation of `embedSub` outside `S`. -/
@[simp, scoped grind =]
theorem embedSub_of_notMem {n : ℕ} {R : Type*} [Zero R] (S : Finset (Fin n)) (y : S → R)
    {i : Fin n} (hi : i ∉ S) : embedSub S y i = 0 :=
  dite_eq_right hi

/-- The support of `embedSub S y` is contained in `S`. -/
private theorem coordSupp_embedSub_subset {n : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (S : Finset (Fin n)) (y : S → R) : coordSupp (embedSub S y) ⊆ S := by
  intro i hi
  by_contra hni
  exact ((mem_coordSupp (embedSub S y) i).mp hi) (embedSub_of_notMem S y hni)

/-- Cardinality of the support of `embedSub S y` equals the number of nonzero entries of `y`. -/
private theorem card_coordSupp_embedSub {n : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (S : Finset (Fin n)) (y : S → R) :
    (coordSupp (embedSub S y)).card = (univ.filter fun j : S => y j ≠ 0).card := by
  refine Finset.card_bij (fun i hi => ⟨i, coordSupp_embedSub_subset S y hi⟩) ?_ ?_ ?_
  · intro i hi
    have hiS := coordSupp_embedSub_subset S y hi
    simpa [embedSub_of_mem S y hiS] using (mem_coordSupp (embedSub S y) i).mp hi
  · intro _ _ _ _ h
    exact congrArg Subtype.val h
  · intro j hj
    refine ⟨j.val, ?_, Subtype.ext rfl⟩
    rw [mem_coordSupp, embedSub_of_mem S y j.property]
    exact (mem_filter.mp hj).2

/-- Restricting `x` to `S = coordSupp x` and re-embedding recovers `x`. -/
private theorem embedSub_restrict_eq_self {n : ℕ} {R : Type*} [Zero R] [DecidableEq R]
    (x : Fin n → R) : embedSub (coordSupp x) (fun j => x j.val) = x := by
  ext i
  by_cases hi : x i = 0
  · rw [embedSub_of_notMem (coordSupp x) _ (by simp [hi]), hi]
  · rw [embedSub_of_mem (coordSupp x) _ (by simp [hi])]

/-- Common zero locus `Z(p_1, …, p_r)` of a finite polynomial family over `ZMod q`. -/
noncomputable def zeroLocus {n r q : ℕ} [NeZero q]
    (F : Fin r → MvPolynomial (Fin n) (ZMod q)) : Finset (Fin n → ZMod q) :=
  open Classical in univ.filter fun x => ∀ i, MvPolynomial.eval x (F i) = 0

/-- Membership characterization for `zeroLocus`. -/
@[simp, scoped grind =]
theorem mem_zeroLocus {n r q : ℕ} [NeZero q]
    (F : Fin r → MvPolynomial (Fin n) (ZMod q)) (x : Fin n → ZMod q) :
    x ∈ zeroLocus F ↔ ∀ i, MvPolynomial.eval x (F i) = 0 := by
  classical simp [zeroLocus]

/-- Restriction `p|_S` of `p : MvPolynomial (Fin n) R` to variables in `S` (setting variables
outside `S` to `0`). -/
private noncomputable def restrictPoly {n : ℕ} {R : Type*} [CommSemiring R]
    (S : Finset (Fin n)) (p : MvPolynomial (Fin n) R) : MvPolynomial S R :=
  MvPolynomial.aeval
    (fun i => if h : i ∈ S then MvPolynomial.X ⟨i, h⟩ else (0 : MvPolynomial S R)) p

/-- Evaluating `restrictPoly S p` at `y : S → R` equals evaluating `p` at `embedSub S y`. -/
@[local simp]
private theorem eval_restrictPoly_eq {n : ℕ} {R : Type*} [CommSemiring R]
    (S : Finset (Fin n)) (p : MvPolynomial (Fin n) R) (y : S → R) :
    MvPolynomial.eval y (restrictPoly S p) = MvPolynomial.eval (embedSub S y) p := by
  unfold restrictPoly
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hf]
    by_cases hi : i ∈ S <;> simp [hi, embedSub]

/-- Variable restriction does not increase total degree. -/
private theorem totalDegree_restrictPoly_le {n : ℕ} {R : Type*} [CommSemiring R]
    (S : Finset (Fin n)) (p : MvPolynomial (Fin n) R) :
    (restrictPoly S p).totalDegree ≤ p.totalDegree :=
  Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le (fun i => by
    split_ifs
    · simpa [MvPolynomial.X] using
        MvPolynomial.totalDegree_monomial_le (Finsupp.single (⟨i, ‹_›⟩ : S) 1) (1 : R)
    · simp) p

/-- Restricted zero locus `Z_S(p_1, …, p_r) ⊆ (S → ZMod q)`. -/
noncomputable def restrictedZeroLocus {n r q : ℕ} [NeZero q]
    (S : Finset (Fin n)) (F : Fin r → MvPolynomial (Fin n) (ZMod q)) : Finset (S → ZMod q) :=
  open Classical in univ.filter fun y => ∀ i, MvPolynomial.eval y (restrictPoly S (F i)) = 0

/-- Membership in `restrictedZeroLocus` matches membership of the zero-extension in `zeroLocus`. -/
@[simp, scoped grind =]
theorem mem_restrictedZeroLocus {n r q : ℕ} [NeZero q]
    (S : Finset (Fin n)) (F : Fin r → MvPolynomial (Fin n) (ZMod q)) (y : S → ZMod q) :
    y ∈ restrictedZeroLocus S F ↔ embedSub S y ∈ zeroLocus F := by
  classical simp [restrictedZeroLocus]

/-- **Corollary 6.2 (`cor:density`) of TR26-360**: if `F` is a family of `r` polynomials of degree
at most `d` over `ZMod q` (`q` prime) and `Z_S(F)` is nonempty, then
`|Z_S(F)| / q ^ |S| ≥ 1 / q ^ (d * r)`. -/
theorem restricted_zeroLocus_density_ge {n r q d : ℕ} [Fact q.Prime]
    (S : Finset (Fin n)) (F : Fin r → MvPolynomial (Fin n) (ZMod q))
    (hdeg : ∀ i, (F i).totalDegree ≤ d)
    (hne : (restrictedZeroLocus S F).Nonempty) :
    (1 : ℝ) / (q : ℝ) ^ (d * r) ≤
      ((restrictedZeroLocus S F).card : ℝ) / (q : ℝ) ^ S.card := by
  classical
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  by_cases hS : d * r ≤ S.card
  · obtain ⟨y₀, hy₀⟩ := hne
    have hy₀' : ∀ i, MvPolynomial.eval y₀ (restrictPoly S (F i)) = 0 := fun i => by
      have h1 := (mem_zeroLocus F (embedSub S y₀)).mp ((mem_restrictedZeroLocus S F y₀).mp hy₀) i
      rwa [← eval_restrictPoly_eq] at h1
    have hwarn := pow_sub_le_card_solutions_zmod (p := q)
      (fun i => restrictPoly S (F i)) hy₀'
    have hsum_deg : ∑ i : Fin r, (restrictPoly S (F i)).totalDegree ≤ d * r := by
      calc ∑ i : Fin r, (restrictPoly S (F i)).totalDegree
          ≤ ∑ _i : Fin r, d := Finset.sum_le_sum fun i _ =>
              (totalDegree_restrictPoly_le S (F i)).trans (hdeg i)
        _ = d * r := by simp [mul_comm]
    have hcard_S : Fintype.card S = S.card := Fintype.card_coe S
    have hpow_le : q ^ (S.card - d * r) ≤ (restrictedZeroLocus S F).card := by
      have h1 : q ^ (S.card - d * r) ≤
          q ^ (Fintype.card S - ∑ i : Fin r, (restrictPoly S (F i)).totalDegree) :=
        Nat.pow_le_pow_right (Fact.out : q.Prime).pos (by omega)
      refine h1.trans (hwarn.trans (le_of_eq (congrArg Finset.card ?_)))
      ext y; simp [restrictedZeroLocus]
    have hpow_real : (q : ℝ) ^ (S.card - d * r) ≤ ((restrictedZeroLocus S F).card : ℝ) := by
      exact_mod_cast hpow_le
    calc (q : ℝ) ^ S.card = (q : ℝ) ^ (S.card - d * r + d * r) := by rw [Nat.sub_add_cancel hS]
      _ = (q : ℝ) ^ (S.card - d * r) * (q : ℝ) ^ (d * r) := pow_add _ _ _
      _ ≤ ((restrictedZeroLocus S F).card : ℝ) * (q : ℝ) ^ (d * r) := by gcongr
  · have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).one_lt.le
    have hcard1 : (1 : ℝ) ≤ ((restrictedZeroLocus S F).card : ℝ) := by
      exact_mod_cast hne.card_pos
    calc (q : ℝ) ^ S.card ≤ (q : ℝ) ^ (d * r) := pow_le_pow_right₀ hq1 (by omega)
      _ = 1 * (q : ℝ) ^ (d * r) := (one_mul _).symm
      _ ≤ ((restrictedZeroLocus S F).card : ℝ) * (q : ℝ) ^ (d * r) := by gcongr

/-! ### Chernoff support bound on `S → ZMod q` -/

/-- Exact exponential moment `∑_{y : S → ZMod q} 2 ^ (-#{j | y j = 0}) = (q - 1/2) ^ |S|`. -/
private theorem sum_two_rpow_neg_zeroCount {n q : ℕ} [NeZero q] (S : Finset (Fin n)) :
    (∑ y : S → ZMod q,
      (2 : ℝ) ^ (-(((univ.filter fun j : S => y j = 0).card : ℕ) : ℝ))) =
    ((q : ℝ) - 1 / 2) ^ S.card := by
  have hone : ∑ a : ZMod q, (if a = 0 then (1 / 2 : ℝ) else 1) = (q : ℝ) - 1 / 2 := by
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod q)), ite_eq_left rfl,
      Finset.sum_congr rfl fun a ha => ite_eq_right (mem_erase.mp ha).1]
    simp only [Finset.sum_const, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ,
      ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_sub (Nat.pos_of_ne_zero (NeZero.ne q)),
      Nat.cast_one]
    ring
  calc (∑ y : S → ZMod q, (2 : ℝ) ^ (-(((univ.filter fun j : S => y j = 0).card : ℕ) : ℝ)))
      = ∑ y : S → ZMod q, ∏ j : S, (if y j = 0 then (1 / 2 : ℝ) else 1) :=
        Finset.sum_congr rfl fun y _ => by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
            Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    _ = ∏ _j : S, ∑ a : ZMod q, (if a = 0 then (1 / 2 : ℝ) else 1) :=
        (Fintype.prod_sum (fun (_ : S) (a : ZMod q) => if a = 0 then (1 / 2 : ℝ) else 1)).symm
    _ = ((q : ℝ) - 1 / 2) ^ S.card := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hone]

/-- Elementary logarithm inequality: for `q ≥ 2`, `Real.log q ≤ q / 2`. -/
private theorem log_le_half_self {q : ℕ} (hq : 2 ≤ q) : Real.log (q : ℝ) ≤ (q : ℝ) / 2 := by
  have hq0 : (0 : ℝ) < (q : ℝ) / 2 := by positivity
  have h1 : Real.log ((q : ℝ) / 2) ≤ (q : ℝ) / 2 - 1 := Real.log_le_sub_one_of_pos hq0
  have h2 : Real.log (q : ℝ) = Real.log ((q : ℝ) / 2) + Real.log 2 := by
    rw [← Real.log_mul hq0.ne' (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf
  have h3 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  linarith

/-- **Chernoff support-shrinking bound (TR26-360 §6)**: for uniform `y : S → ZMod q` (`q ≥ 1`),
the fraction of vectors with `|supp(y)| > (1 - 1 / (2 q)) |S|` is at most
`exp (-|S| / (12 q ^ 2))`. -/
theorem support_gt_prob_le_exp {n q : ℕ} [NeZero q] (S : Finset (Fin n)) :
    let bad := univ.filter fun y : S → ZMod q =>
      (1 - (1 : ℝ) / (2 * (q : ℝ))) * (S.card : ℝ) <
        ((coordSupp (embedSub S y)).card : ℝ)
    (bad.card : ℝ) / (q : ℝ) ^ S.card ≤
      Real.exp (-((S.card : ℝ) / (12 * (q : ℝ) ^ 2))) := by
  intro bad
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  set m : ℝ := (S.card : ℝ)
  have hbad_zero : ∀ y ∈ bad,
      (((univ.filter fun j : S => y j = 0).card : ℕ) : ℝ) < m / (2 * (q : ℝ)) := fun y hy => by
    have hgt : (1 - (1 : ℝ) / (2 * (q : ℝ))) * m < ((coordSupp (embedSub S y)).card : ℝ) :=
      (mem_filter.mp hy).2
    rw [card_coordSupp_embedSub] at hgt
    have hpart : (univ.filter fun j : S => y j = 0).card +
        (univ.filter fun j : S => y j ≠ 0).card = S.card := by
      simpa [Fintype.card_coe] using
        Finset.card_filter_add_card_filter_not (s := (univ : Finset S)) (p := fun j : S => y j = 0)
    have hpartR : (((univ.filter fun j : S => y j = 0).card : ℕ) : ℝ) +
        (((univ.filter fun j : S => y j ≠ 0).card : ℕ) : ℝ) = m := by
      dsimp only [m]
      exact_mod_cast hpart
    have hrew : (1 - (1 : ℝ) / (2 * (q : ℝ))) * m = m - m / (2 * (q : ℝ)) := by ring
    linarith
  have hmarkov : (bad.card : ℝ) * (2 : ℝ) ^ (-(m / (2 * (q : ℝ)))) ≤
      ((q : ℝ) - 1 / 2) ^ S.card := by
    calc (bad.card : ℝ) * (2 : ℝ) ^ (-(m / (2 * (q : ℝ))))
        = ∑ _y ∈ bad, (2 : ℝ) ^ (-(m / (2 * (q : ℝ)))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ bad, (2 : ℝ) ^ (-(((univ.filter fun j : S => y j = 0).card : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun y hy =>
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (hbad_zero y hy).le)
      _ ≤ ∑ y : S → ZMod q, (2 : ℝ) ^ (-(((univ.filter fun j : S => y j = 0).card : ℕ) : ℝ)) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
      _ = ((q : ℝ) - 1 / 2) ^ S.card := sum_two_rpow_neg_zeroCount S
  have hdiv : (bad.card : ℝ) / (q : ℝ) ^ S.card ≤
      (2 : ℝ) ^ (m / (2 * (q : ℝ))) * (1 - 1 / (2 * (q : ℝ))) ^ S.card := by
    have hmul := mul_le_mul_of_nonneg_right hmarkov
      (show (0 : ℝ) ≤ (2 : ℝ) ^ (m / (2 * (q : ℝ))) by positivity)
    rw [mul_assoc, ← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero, mul_one] at hmul
    rw [div_le_iff₀ (by positivity)]
    have hqsub : ((q : ℝ) - 1 / 2) ^ S.card =
        (1 - 1 / (2 * (q : ℝ))) ^ S.card * (q : ℝ) ^ S.card := by
      rw [← mul_pow]
      congr 1
      field_simp
    rw [hqsub] at hmul
    linarith
  have hexp1 : (1 - 1 / (2 * (q : ℝ))) ^ S.card ≤ Real.exp (-(m / (2 * (q : ℝ)))) :=
    Real.one_sub_pow_le_exp
      (by rw [div_le_one (by positivity)]; linarith)
      (by dsimp only [m]; ring_nf; exact le_rfl)
  calc (bad.card : ℝ) / (q : ℝ) ^ S.card
      ≤ Real.exp (Real.log 2 * (m / (2 * (q : ℝ)))) * Real.exp (-(m / (2 * (q : ℝ)))) := by
          rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact hdiv.trans (mul_le_mul_of_nonneg_left hexp1 (by positivity))
    _ = Real.exp (-(1 - Real.log 2) * (m / (2 * (q : ℝ)))) := by
          rw [← Real.exp_add]
          congr 1
          ring
    _ ≤ Real.exp (-(m / (12 * (q : ℝ) ^ 2))) := by
          refine Real.exp_le_exp.mpr ?_
          have hlog2 : Real.log 2 < 7 / 10 := Real.log_two_lt_d9.trans (by norm_num)
          have hcoef : (1 : ℝ) / (12 * (q : ℝ) ^ 2) ≤ (1 - Real.log 2) / (2 * (q : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          have hprod := mul_le_mul_of_nonneg_left hcoef (show (0 : ℝ) ≤ m from Nat.cast_nonneg _)
          ring_nf at hprod ⊢
          linarith

/-- For `|S| ≥ 20 d r q ^ 3` (`q ≥ 1`, `d * r ≥ 1`), the support-overflow tail
`exp (-|S| / (12 q ^ 2))` is at most `1 / q ^ (d * r + 1)`. -/
theorem support_gt_prob_le_inv_pow {n q d r : ℕ} [NeZero q] (hdr : 1 ≤ d * r)
    (S : Finset (Fin n)) (hS : 20 * d * r * q ^ 3 ≤ S.card) :
    let bad := univ.filter fun y : S → ZMod q =>
      (1 - (1 : ℝ) / (2 * (q : ℝ))) * (S.card : ℝ) <
        ((coordSupp (embedSub S y)).card : ℝ)
    (bad.card : ℝ) / (q : ℝ) ^ S.card ≤ (1 : ℝ) / (q : ℝ) ^ (d * r + 1) := by
  intro bad
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  refine (support_gt_prob_le_exp S).trans ?_
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)) with rfl | hq1
  · simp only [Nat.cast_one, one_pow, div_one]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  · have hq : 2 ≤ q := hq1
    have hpow : (1 : ℝ) / (q : ℝ) ^ (d * r + 1) =
        Real.exp (-(((d * r + 1 : ℕ) : ℝ) * Real.log (q : ℝ))) := by
      rw [one_div, Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hq_pos]
    rw [hpow]
    refine Real.exp_le_exp.mpr ?_
    have hlog : Real.log (q : ℝ) ≤ (q : ℝ) / 2 := log_le_half_self hq
    have hS_real : (20 : ℝ) * (d * r : ℕ) * (q : ℝ) ^ 3 ≤ (S.card : ℝ) := by
      have : 20 * (d * r) * q ^ 3 ≤ S.card := by
        calc 20 * (d * r) * q ^ 3 = 20 * d * r * q ^ 3 := by ring
          _ ≤ S.card := hS
      exact_mod_cast this
    have hq_real : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have h1 : (((d * r + 1 : ℕ) : ℝ)) * Real.log (q : ℝ) ≤ (d * r : ℕ) * (q : ℝ) := by
      have hle : (((d * r + 1 : ℕ) : ℝ)) ≤ 2 * (d * r : ℕ) := by cast_linarith [hdr]
      calc (((d * r + 1 : ℕ) : ℝ)) * Real.log (q : ℝ)
          ≤ (2 * (d * r : ℕ)) * ((q : ℝ) / 2) :=
            mul_le_mul hle hlog (Real.log_nonneg (by linarith)) (by positivity)
        _ = (d * r : ℕ) * (q : ℝ) := by ring
    have h2 : (d * r : ℕ) * (q : ℝ) ≤ (S.card : ℝ) / (12 * (q : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (q : ℝ)]
    linarith

/-! ### Algorithm 3 analysis (`thm:tessellation`) -/

/-- **Single-round success probability of Algorithm 3 (`thm:tessellation`)**: when
`20 d r q ^ 3 ≤ |S|` (`q` prime, `d * r ≥ 1`) and `Z_S(F)` is nonempty, a uniform sample
`y : S → ZMod q` satisfies BOTH `embedSub S y ∈ zeroLocus F` and
`|supp(embedSub S y)| ≤ (1 - 1 / (2 q)) |S|` with probability at least `1 / q ^ (d * r + 1)`. -/
theorem tessellation_round_good_prob_ge {n r q d : ℕ} [Fact q.Prime]
    (hdr : 1 ≤ d * r) (S : Finset (Fin n)) (hS : 20 * d * r * q ^ 3 ≤ S.card)
    (F : Fin r → MvPolynomial (Fin n) (ZMod q)) (hdeg : ∀ i, (F i).totalDegree ≤ d)
    (hne : (restrictedZeroLocus S F).Nonempty) :
    let good := univ.filter fun y : S → ZMod q =>
      embedSub S y ∈ zeroLocus F ∧
      ((coordSupp (embedSub S y)).card : ℝ) ≤ (1 - (1 : ℝ) / (2 * (q : ℝ))) * (S.card : ℝ)
    (1 : ℝ) / (q : ℝ) ^ (d * r + 1) ≤ (good.card : ℝ) / (q : ℝ) ^ S.card := by
  intro good
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hq_pos : (0 : ℝ) < q := by positivity
  have hdens := restricted_zeroLocus_density_ge S F hdeg hne
  have hbad := support_gt_prob_le_inv_pow hdr S hS
  set bad := univ.filter fun y : S → ZMod q =>
    (1 - (1 : ℝ) / (2 * (q : ℝ))) * (S.card : ℝ) < ((coordSupp (embedSub S y)).card : ℝ)
  have hsub : restrictedZeroLocus S F ⊆ good ∪ bad := fun y hy => by
    rw [mem_union]
    by_cases h : ((coordSupp (embedSub S y)).card : ℝ) ≤
        (1 - (1 : ℝ) / (2 * (q : ℝ))) * (S.card : ℝ)
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _, (mem_restrictedZeroLocus S F y).mp hy, h⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_univ _, lt_of_not_ge h⟩)
  have hcardR : ((restrictedZeroLocus S F).card : ℝ) ≤ (good.card : ℝ) + (bad.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le good bad)
  have hdiff : (1 : ℝ) / (q : ℝ) ^ (d * r) - (1 : ℝ) / (q : ℝ) ^ (d * r + 1) ≤
      (good.card : ℝ) / (q : ℝ) ^ S.card := by
    have hdiv : ((restrictedZeroLocus S F).card : ℝ) / (q : ℝ) ^ S.card ≤
        (good.card : ℝ) / (q : ℝ) ^ S.card + (bad.card : ℝ) / (q : ℝ) ^ S.card := by
      rw [← add_div]; exact div_le_div_of_nonneg_right hcardR (by positivity)
    linarith
  have hstep : (1 : ℝ) / (q : ℝ) ^ (d * r + 1) ≤
      (1 : ℝ) / (q : ℝ) ^ (d * r) - (1 : ℝ) / (q : ℝ) ^ (d * r + 1) := by
    rw [pow_succ, show (1 : ℝ) / ((q : ℝ) ^ (d * r) * (q : ℝ)) =
      (1 : ℝ) / (q : ℝ) ^ (d * r) * ((q : ℝ)⁻¹) by ring]
    have hinv : (q : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_iff_one_le_mul₀ hq_pos]
      cast_linarith [hq2]
    have hpow_pos : (0 : ℝ) < (1 : ℝ) / (q : ℝ) ^ (d * r) := by positivity
    nlinarith
  exact hstep.trans hdiff

/-- **Round-count bound for Algorithm 3 (`thm:tessellation`)**: shrinking a positive support size
by at least `1 - 1 / (2 q)` each round from `≤ n` reaches `< 1` (hence terminates well before) in
at most `k` rounds whenever `2 * q * Real.log n < k`. -/
theorem tessellation_rounds_bound {n q k : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (hk : 2 * (q : ℝ) * Real.log (n : ℝ) < (k : ℝ)) :
    (1 - (1 : ℝ) / (2 * (q : ℝ))) ^ k * (n : ℝ) < 1 := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hn0 : (0 : ℝ) < n := by positivity
  have hpow : (1 - (1 : ℝ) / (2 * (q : ℝ))) ^ k ≤ Real.exp (-((k : ℝ) / (2 * (q : ℝ)))) :=
    Real.one_sub_pow_le_exp
      (by rw [div_le_one (by positivity)]; cast_linarith [hq])
      (by ring_nf; exact le_rfl)
  have hexp_lt : Real.exp (-((k : ℝ) / (2 * (q : ℝ)))) * (n : ℝ) < 1 := by
    rw [← Real.exp_log hn0, ← Real.exp_add]
    refine Real.exp_lt_one_iff.mpr ?_
    have hdiv : Real.log (n : ℝ) < (k : ℝ) / (2 * (q : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    linarith
  exact (mul_le_mul_of_nonneg_right hpow hn0.le).trans_lt hexp_lt

/-- **Overall success probability of Algorithm 3 (`thm:tessellation`)**: if each of at most `K`
rounds draws `t` independent samples with per-sample success `p ≥ 1 / q ^ (d * r + 1)` and
`t * p ≥ Real.log (4 * K)`, then the union bound over all `K` rounds gives total failure
probability `≤ 1 / 4`, i.e., success probability `≥ 3 / 4 ≥ 2 / 3`. -/
theorem tessellation_success_prob_ge {K t : ℕ} {p : ℝ} (hK : 1 ≤ K) (hp1 : p ≤ 1)
    (ht : Real.log (4 * (K : ℝ)) ≤ (t : ℝ) * p) :
    (3 / 4 : ℝ) ≤ 1 - (K : ℝ) * (1 - p) ^ t := by
  have hK0 : (0 : ℝ) < K := by positivity
  have h1 : (1 - p) ^ t ≤ Real.exp (-((t : ℝ) * p)) :=
    Real.one_sub_pow_le_exp hp1 le_rfl
  have h2 : Real.exp (-((t : ℝ) * p)) ≤ 1 / (4 * (K : ℝ)) := by
    have h4K : (0 : ℝ) < 4 * (K : ℝ) := by positivity
    rw [one_div, ← Real.exp_log h4K, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have h3 : (K : ℝ) * (1 - p) ^ t ≤ 1 / 4 := by
    calc (K : ℝ) * (1 - p) ^ t
        ≤ (K : ℝ) * (1 / (4 * (K : ℝ))) := mul_le_mul_of_nonneg_left (h1.trans h2) hK0.le
      _ = 1 / 4 := by field_simp
  linarith

/-- **Existence of a sparse shift in any nonempty polynomial zero locus (TR26-360 Theorem 6.3 /
`thm:tessellation`, deterministic existential corollary)**: for any prime `q`, any `r` polynomials
`F : Fin r → MvPolynomial (Fin n) (ZMod q)` of degree `≤ d` with `Z(F) ≠ ∅`, and any input
`x : Fin n → ZMod q`, there exists a shift `s : Fin n → ZMod q` such that `x + s ∈ Z(F)` and
`|supp(s)| < 20 d r q ^ 3` (or `s = 0` when `d * r = 0`). -/
theorem exists_sparse_shift_in_zeroLocus {n r q d : ℕ} [Fact q.Prime]
    (F : Fin r → MvPolynomial (Fin n) (ZMod q)) (hdeg : ∀ i, (F i).totalDegree ≤ d)
    (hne : (zeroLocus F).Nonempty) (x : Fin n → ZMod q) :
    ∃ s : Fin n → ZMod q, x + s ∈ zeroLocus F ∧
      (coordSupp s).card ≤ 20 * d * r * q ^ 3 ∧
      (1 ≤ d * r → (coordSupp s).card < 20 * d * r * q ^ 3) := by
  classical
  let G : Fin r → MvPolynomial (Fin n) (ZMod q) := fun i => MvPolynomial.shift x (F i)
  have hG_eval : ∀ (s : Fin n → ZMod q) (i : Fin r),
      MvPolynomial.eval s (G i) = MvPolynomial.eval (x + s) (F i) := fun s i => by
    rw [MvPolynomial.eval_shift]
    exact congrArg (fun v => MvPolynomial.eval v (F i)) (funext fun k => add_comm (s k) (x k))
  have hG_deg : ∀ i, (G i).totalDegree ≤ d := fun i =>
    (MvPolynomial.totalDegree_shift_le x (F i)).trans (hdeg i)
  have hG_ne : (zeroLocus G).Nonempty := by
    obtain ⟨w, hw⟩ := hne
    refine ⟨w - x, (mem_zeroLocus G (w - x)).mpr fun i => ?_⟩
    rw [hG_eval, add_sub_cancel]; exact (mem_zeroLocus F w).mp hw i
  rcases Nat.eq_zero_or_pos (d * r) with hdr0 | hdr
  · obtain ⟨s, hs⟩ := hG_ne
    refine ⟨0, (mem_zeroLocus F _).mpr fun i => ?_, by simp, fun h => by omega⟩
    have hi0 : (G i).totalDegree = 0 := by
      rcases mul_eq_zero.mp hdr0 with rfl | hr0
      · exact Nat.eq_zero_of_le_zero (hG_deg i)
      · exact Fin.elim0 (hr0 ▸ i)
    have hconst : MvPolynomial.eval (0 : Fin n → ZMod q) (G i) = MvPolynomial.eval s (G i) := by
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hi0]; simp
    rw [hG_eval, add_zero] at hconst
    simpa [add_zero] using hconst.trans ((mem_zeroLocus G s).mp hs i)
  · have hq_pos : 0 < q := (Fact.out : q.Prime).pos
    have hbound_pos : 0 < 20 * d * r * q ^ 3 := by
      have : 0 < 20 * (d * r) * q ^ 3 := by positivity
      linarith [show 20 * (d * r) * q ^ 3 = 20 * d * r * q ^ 3 by ring]
    have hstep : ∀ k : ℕ, ∀ s : Fin n → ZMod q, s ∈ zeroLocus G → (coordSupp s).card ≤ k →
        ∃ s' : Fin n → ZMod q, s' ∈ zeroLocus G ∧ (coordSupp s').card < 20 * d * r * q ^ 3 := by
      intro k
      induction k with
      | zero => intro s hs hle; exact ⟨s, hs, by omega⟩
      | succ k ih =>
        intro s hs hle
        by_cases hlt : (coordSupp s).card < 20 * d * r * q ^ 3
        · exact ⟨s, hs, hlt⟩
        · push Not at hlt
          set S := coordSupp s
          have hSne : (restrictedZeroLocus S G).Nonempty :=
            ⟨fun j => s j.val, (mem_restrictedZeroLocus S G _).mpr
              (by rwa [embedSub_restrict_eq_self])⟩
          have hprob := tessellation_round_good_prob_ge hdr S hlt G hG_deg hSne
          set good := univ.filter fun y : S → ZMod q =>
            embedSub S y ∈ zeroLocus G ∧
            ((coordSupp (embedSub S y)).card : ℝ) ≤
              (1 - (1 : ℝ) / (2 * (q : ℝ))) * (S.card : ℝ)
          have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq_pos
          have hgood_pos : (0 : ℝ) < (good.card : ℝ) :=
            (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < (q : ℝ) ^ S.card)).mp
              (lt_of_lt_of_le (by positivity) hprob)
          obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hgood_pos)
          obtain ⟨hyZ, hyCard⟩ := (mem_filter.mp hy).2
          have hS0 : (0 : ℝ) < S.card := Nat.cast_pos.mpr (by omega)
          have hstrict : (coordSupp (embedSub S y)).card < S.card := by
            have hpos : (0 : ℝ) < (1 : ℝ) / (2 * (q : ℝ)) * (S.card : ℝ) := by positivity
            have hlt1 : (1 - (1 : ℝ) / (2 * (q : ℝ))) * (S.card : ℝ) < (S.card : ℝ) := by linarith
            exact_mod_cast hyCard.trans_lt hlt1
          exact ih (embedSub S y) hyZ (by omega)
    obtain ⟨s₀, hs₀⟩ := hG_ne
    obtain ⟨s, hs, hlt⟩ := hstep n s₀ hs₀ (card_coordSupp_le s₀)
    refine ⟨s, (mem_zeroLocus F _).mpr fun i => ?_, hlt.le, fun _ => hlt⟩
    simpa [hG_eval] using (mem_zeroLocus G s).mp hs i

/-! ### Explicit quadratic maps and sparse-shift recovery (`lem:shifting`) -/

/-- Explicit quadratic map `Q : R^n → R^n` given by `Q_i(x) = xᵀ A_i x + ℓ_i ⬝ᵥ x + c_i`. -/
@[ext]
structure QuadMap (R : Type*) (n : ℕ) where
  /-- Quadratic-form matrices `A_1, …, A_n ∈ R^{n × n}`. -/
  quad : Fin n → Matrix (Fin n) (Fin n) R
  /-- Linear-term vectors `ℓ_1, …, ℓ_n ∈ R^n`. -/
  lin : Fin n → (Fin n → R)
  /-- Constant terms `c_1, …, c_n ∈ R`. -/
  const : Fin n → R

namespace QuadMap

variable {R : Type*} {n : ℕ}

/-- Evaluation of an explicit quadratic map `Q : R^n → R^n`. -/
@[expose] def eval [CommRing R] (Q : QuadMap R n) (x : Fin n → R) : Fin n → R :=
  fun i => dotProduct x ((Q.quad i).mulVec x) + dotProduct (Q.lin i) x + Q.const i

/-- Coordinate formula for `QuadMap.eval`. -/
@[simp, scoped grind =]
theorem eval_apply [CommRing R] (Q : QuadMap R n) (x : Fin n → R) (i : Fin n) :
    Q.eval x i = dotProduct x ((Q.quad i).mulVec x) + dotProduct (Q.lin i) x + Q.const i :=
  rfl

/-- Sparse-shift recovery formula computing `Q(x)` from `y = Q(x + s)` and `s`:
`y_i - xᵀ A_i s - sᵀ A_i (x + s) - ℓ_i ⬝ᵥ s` (TR26-360 Lemma 6.4 / Algorithm 4 line 2019). -/
@[expose] def shiftRecover [CommRing R] (Q : QuadMap R n) (x y s : Fin n → R) : Fin n → R :=
  fun i =>
    y i - dotProduct x ((Q.quad i).mulVec s) - dotProduct s ((Q.quad i).mulVec (x + s)) -
      dotProduct (Q.lin i) s

/-- Coordinate formula for `QuadMap.shiftRecover`. -/
@[simp, scoped grind =]
theorem shiftRecover_apply [CommRing R] (Q : QuadMap R n) (x y s : Fin n → R) (i : Fin n) :
    Q.shiftRecover x y s i =
      y i - dotProduct x ((Q.quad i).mulVec s) - dotProduct s ((Q.quad i).mulVec (x + s)) -
        dotProduct (Q.lin i) s :=
  rfl

/-- **Lemma 6.4 (`lem:shifting`) of TR26-360 — Exact algebraic shift recovery**:
for any `CommRing R`, `Q : QuadMap R n`, and `x, s : Fin n → R`,
`Q.shiftRecover x (Q.eval (x + s)) s = Q.eval x`. -/
@[simp, scoped grind =]
theorem shiftRecover_eq [CommRing R] (Q : QuadMap R n) (x s : Fin n → R) :
    Q.shiftRecover x (Q.eval (x + s)) s = Q.eval x := by
  ext i
  simp only [shiftRecover_apply, eval_apply, Matrix.mulVec_add, add_dotProduct, dotProduct_add]
  ring

/-- Sparse evaluation identity: every term in `shiftRecover` sums only over indices in
`coordSupp s`, showing each coordinate uses at most `|coordSupp s|` matrix-column / row evaluations
(overall `O(d n^2)` field operations across all `n` coordinates when `|coordSupp s| ≤ d`). -/
theorem shiftRecover_eq_sum_supp [CommRing R] [DecidableEq R] (Q : QuadMap R n)
    (x y s : Fin n → R) (i : Fin n) :
    Q.shiftRecover x y s i =
      y i -
      (∑ j ∈ coordSupp s, (∑ k : Fin n, x k * Q.quad i k j) * s j) -
      (∑ j ∈ coordSupp s, s j * (∑ k : Fin n, Q.quad i j k * (x k + s k))) -
      (∑ j ∈ coordSupp s, Q.lin i j * s j) := by
  have h1 : dotProduct x ((Q.quad i).mulVec s) =
      ∑ j ∈ coordSupp s, (∑ k : Fin n, x k * Q.quad i k j) * s j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_subset (Finset.subset_univ (coordSupp s))]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    · intro j _ hj; simp [show s j = 0 by simpa [coordSupp] using hj]
  have h2 : dotProduct s ((Q.quad i).mulVec (x + s)) =
      ∑ j ∈ coordSupp s, s j * (∑ k : Fin n, Q.quad i j k * (x k + s k)) := by
    simp only [dotProduct, Matrix.mulVec, Pi.add_apply]
    rw [← Finset.sum_subset (Finset.subset_univ (coordSupp s))]
    intro j _ hj; simp [show s j = 0 by simpa [coordSupp] using hj]
  have h3 : dotProduct (Q.lin i) s = ∑ j ∈ coordSupp s, Q.lin i j * s j := by
    simp only [dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ (coordSupp s))]
    intro j _ hj; simp [show s j = 0 by simpa [coordSupp] using hj]
  rw [shiftRecover_apply, h1, h2, h3]

/-- Over `ZMod 2`, every coordinate function `x ↦ Q.eval x i` of a `QuadMap` has Boolean algebraic
degree at most `2` (connecting `QuadMap (ZMod 2) n` directly to Layer A's
`quad_seven_point_recovery`). -/
theorem boolAlgDeg_eval_le_two (Q : QuadMap (ZMod 2) n) (i : Fin n) :
    boolAlgDeg (fun x => Q.eval x i) ≤ 2 := by
  have hquad : boolAlgDeg (fun x : Fin n → ZMod 2 => dotProduct x ((Q.quad i).mulVec x)) ≤ 2 := by
    have heq : (fun x : Fin n → ZMod 2 => dotProduct x ((Q.quad i).mulVec x)) =
        fun x => ∑ j : Fin n, ∑ k : Fin n, Q.quad i j k * (x j * x k) := funext fun x => by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [heq]
    refine boolAlgDeg_sum_le univ _ fun j _ => boolAlgDeg_sum_le univ _ fun k _ => ?_
    refine (boolAlgDeg_const_mul_le (Q.quad i j k) (fun x => x j * x k)).trans
      ((boolAlgDeg_mul_le (fun x => x j) (fun x => x k)).trans ?_)
    exact Nat.add_le_add (boolAlgDeg_coord_le_one j) (boolAlgDeg_coord_le_one k)
  have hlin : boolAlgDeg (fun x : Fin n → ZMod 2 => dotProduct (Q.lin i) x) ≤ 2 := by
    have heq : (fun x : Fin n → ZMod 2 => dotProduct (Q.lin i) x) =
        fun x => dotProduct x (Q.lin i) := funext fun x => dotProduct_comm _ _
    rw [heq]
    exact (boolAlgDeg_dotProduct_le_one (Q.lin i)).trans (by decide)
  have heval : (fun x => Q.eval x i) =
      ((fun x => dotProduct x ((Q.quad i).mulVec x)) + fun x => dotProduct (Q.lin i) x) +
        fun _ => Q.const i := funext fun _ => rfl
  rw [heval]
  exact (boolAlgDeg_add_le _ _).trans
    (max_le ((boolAlgDeg_add_le _ _).trans (max_le hquad hlin))
      (by rw [boolAlgDeg_const]; exact Nat.zero_le 2))

/-- **Simultaneous 7-point local self-correction for explicit quadratic maps over `𝔽₂ⁿ`**:
for every `Q : QuadMap (ZMod 2) n` and every `w, x₁, x₂, x₃ ∈ 𝔽₂ⁿ`,
`Q(w) = ∑_{ω ∈ {0,1}³ \ {0}} Q(w + ω · x)`. -/
theorem seven_point_recovery (Q : QuadMap (ZMod 2) n) (w x₁ x₂ x₃ : Fin n → ZMod 2) :
    Q.eval w =
      Q.eval (w + x₁) + Q.eval (w + x₂) + Q.eval (w + x₃) +
      Q.eval (w + x₁ + x₂) + Q.eval (w + x₁ + x₃) + Q.eval (w + x₂ + x₃) +
      Q.eval (w + x₁ + x₂ + x₃) := by
  ext i
  exact Cslib.BooleanAnalysis.QuadraticBogolyubov.quad_seven_point_recovery
    (Q.boolAlgDeg_eval_le_two i) w x₁ x₂ x₃

end QuadMap

/-! ### Concrete finite-dimensional witness -/

private def sampleQuadMap : QuadMap (ZMod 2) 3 where
  quad
    | 0 => !![0, 1, 0; 0, 0, 0; 0, 0, 0]
    | 1 => !![0, 0, 0; 0, 0, 1; 0, 0, 0]
    | 2 => !![0, 0, 1; 0, 0, 0; 0, 0, 0]
  lin
    | 0 => ![0, 0, 1]
    | 1 => ![0, 0, 0]
    | 2 => ![1, 0, 0]
  const := ![0, 1, 0]

private example :
    sampleQuadMap.eval ![1, 1, 1] = ![0, 0, 0] ∧
    sampleQuadMap.eval ![1, 0, 1] = ![1, 1, 0] ∧
    (∀ x s : Fin 3 → ZMod 2,
      sampleQuadMap.shiftRecover x (sampleQuadMap.eval (x + s)) s = sampleQuadMap.eval x) ∧
    (∀ w x₁ x₂ x₃ : Fin 3 → ZMod 2,
      sampleQuadMap.eval w =
        sampleQuadMap.eval (w + x₁) + sampleQuadMap.eval (w + x₂) + sampleQuadMap.eval (w + x₃) +
        sampleQuadMap.eval (w + x₁ + x₂) + sampleQuadMap.eval (w + x₁ + x₃) +
        sampleQuadMap.eval (w + x₂ + x₃) + sampleQuadMap.eval (w + x₁ + x₂ + x₃)) :=
  ⟨by decide, by decide, fun x s => sampleQuadMap.shiftRecover_eq x s,
    fun w x₁ x₂ x₃ => sampleQuadMap.seven_point_recovery w x₁ x₂ x₃⟩

end Cslib.Complexity.Quantum.WorstToAverage
