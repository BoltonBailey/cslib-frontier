/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Mathlib/Combinatorics/)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.VanDerWaerden
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import CslibFrontier.Foundations.Data.Matrix.Permanent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gurvits's degree-refined capacity bound and Schrijver's regular bipartite permanent bound

Building on the real-stable polynomial capacity engine
`Cslib.ForMathlib.MvPolynomial.IsRealStable`,
`MvPolynomial.capacity`, `MvPolynomial.isRealStable_coeff_one_finSuccEquiv`, and
`MvPolynomial.capacity_step_of_degree_le` in
`CslibFrontier.Foundations.Combinatorics.VanDerWaerden`, this file develops:

1. **Hurwitz-stability (`IsHStable`) and Gurvits's degree factor (`gurvitsFactor`):**
   For homogeneous polynomials, Hurwitz-stability on `{Re > 0}` coincides with nonzero
   real-stability on `{Im > 0}` (`isHStable_iff_isRealStable_of_isHomogeneous`), immediately
   yielding preservation under `sliceDeriv` (`sliceDeriv_isHStable`), Gurvits's single-variable
   degree-`D` capacity drop (`gurvits_step`), and Gurvits's master inequality
   `p.capacity * ∏ i, gurvitsFactor (min (D i) (n - i)) ≤ p.coeff (1, …, 1)`
   (`gurvits_capacity_lower_bound`) [Gurvits2008], [LaurentSchrijver2010].
2. **Schrijver's permanent and bipartite matching lower bounds:**
   Applying `gurvits_capacity_lower_bound` to `Matrix.rowLinearProd A = ∏ i, ∑ j, A i j * X j`
   (reused from `VanDerWaerden`) with column-support degree bounds yields [Schrijver, *Counting
   1-factors in regular bipartite graphs*][Schrijver1998] for `k`-regular nonnegative integer
   matrices (`Matrix.gurvits_regular_permanent_lower_bound`,
   `Matrix.schrijver_permanent_lower_bound`) and `k`-regular bipartite graphs
   (`Equiv.schrijver_card_filter_forall_rel_ge`).

## Main definitions

* `Cslib.VanDerWaerden.IsNonnegPoly`: coefficientwise nonnegativity of a real multivariate
  polynomial.
* `Cslib.VanDerWaerden.IsHStable`: Hurwitz-stability (no zeros with all coordinates in `{Re > 0}`).
* `Cslib.VanDerWaerden.gurvitsFactor`: Gurvits's degree factor `((d - 1) / d) ^ (d - 1)`.

## Main results

* `Cslib.VanDerWaerden.isHStable_iff_isRealStable_of_isHomogeneous`: equivalence between
  `IsHStable` and nonzero `Cslib.ForMathlib.MvPolynomial.IsRealStable` for homogeneous polynomials.
* `Cslib.VanDerWaerden.sliceDeriv_isHStable`: stability preservation under `∂_{x₀}|_{x₀ = 0}`.
* `Cslib.VanDerWaerden.gurvits_step`: single-variable degree-`D` capacity drop inequality.
* `Cslib.VanDerWaerden.gurvits_capacity_lower_bound`: Gurvits's master lower bound on the
  multilinear coefficient of a homogeneous H-stable polynomial.
* `Matrix.gurvits_regular_permanent_lower_bound`, `Matrix.schrijver_permanent_lower_bound`:
  **Schrijver's theorem** for `k`-regular nonnegative integer matrices.
* `Equiv.schrijver_card_filter_forall_rel_ge`: **Schrijver's theorem** for perfect matchings of
  `k`-regular bipartite graphs.

## References

* [L. Gurvits, *Van der Waerden/Schrijver-Valiant like conjectures and stable (aka hyperbolic)
  homogeneous polynomials: one theorem for all*][Gurvits2008]
* [M. Laurent and A. Schrijver, *On Leonid Gurvits's proof for permanents*][LaurentSchrijver2010]
* [A. Schrijver, *Counting 1-factors in regular bipartite graphs*][Schrijver1998]
-/

public section

open Finset MvPolynomial
open scoped Polynomial

namespace Cslib.VanDerWaerden

/-! ### Core definitions: nonnegativity, H-stability, and Gurvits's factor -/

/-- A real multivariate polynomial has nonnegative coefficients. -/
@[expose]
def IsNonnegPoly {σ : Type*} (p : MvPolynomial σ ℝ) : Prop :=
  ∀ d : σ →₀ ℕ, 0 ≤ p.coeff d

/-- A real polynomial in `n` variables is *H-stable* (Hurwitz-stable) if it has no zero whose
complex coordinates all have strictly positive real part. -/
@[expose]
def IsHStable {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ z : Fin n → ℂ, (∀ i, 0 < (z i).re) → MvPolynomial.aeval z p ≠ 0

/-- Gurvits's degree-`d` capacity drop factor `((d - 1) / d) ^ (d - 1)` (and `1` for `d ≤ 1`). -/
@[expose]
noncomputable def gurvitsFactor (d : ℕ) : ℝ :=
  if d ≤ 1 then 1 else ((d - 1 : ℝ) / (d : ℝ)) ^ (d - 1)

private theorem allOnes_cons (n : ℕ) :
    (Finsupp.equivFunOnFinite.symm (fun _ : Fin n => (1 : ℕ))).cons 1 =
      Finsupp.equivFunOnFinite.symm (fun _ : Fin (n + 1) => (1 : ℕ)) :=
  Finsupp.ext (Fin.cases rfl fun _ => rfl)

private theorem weight_one_eq_sum {n : ℕ} (m : Fin n →₀ ℕ) :
    Finsupp.weight (1 : Fin n → ℕ) m = ∑ i : Fin n, m i := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp only [Pi.one_apply, smul_eq_mul, mul_one]

/-! ### Elementary properties of `gurvitsFactor` -/

theorem gurvitsFactor_zero : gurvitsFactor 0 = 1 := by
  simp only [gurvitsFactor, Nat.zero_le, ↓reduceIte]

theorem gurvitsFactor_one : gurvitsFactor 1 = 1 := by
  simp only [gurvitsFactor, le_refl, ↓reduceIte]

theorem gurvitsFactor_succ (m : ℕ) :
    gurvitsFactor (m + 1) = ((m : ℝ) / (m + 1 : ℝ)) ^ m := by
  cases m with
  | zero => simp [gurvitsFactor]
  | succ m =>
    rw [gurvitsFactor, ite_eq_right (by omega)]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

theorem gurvitsFactor_pos (d : ℕ) : 0 < gurvitsFactor d := by
  unfold gurvitsFactor
  split_ifs with h
  · positivity
  · have : (1 : ℝ) < d := Nat.one_lt_cast.2 (by omega)
    positivity

/-- For `k ≥ 2`, `k * gurvitsFactor k = (k - 1) ^ (k - 1) / k ^ (k - 2)`. -/
theorem mul_gurvitsFactor_eq {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) * gurvitsFactor k = ((k - 1 : ℝ) ^ (k - 1)) / (k : ℝ) ^ (k - 2) := by
  rw [gurvitsFactor, ite_eq_right (by omega), div_pow,
    show k - 1 = (k - 2) + 1 by omega, pow_succ (k : ℝ)]
  have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp

private theorem gurvitsFactor_succ_le : ∀ n : ℕ, gurvitsFactor (n + 1) ≤ gurvitsFactor n
  | 0 => by simp [gurvitsFactor]
  | 1 => by
    rw [gurvitsFactor_succ, gurvitsFactor_one]
    norm_num
  | m + 2 => by
    rw [gurvitsFactor_succ, gurvitsFactor_succ]
    set a : ℝ := m + 1
    set x : ℝ := a / (a + 1)
    set y : ℝ := (a + 1) / (a + 2)
    have ha : 0 < a := by positivity
    have hbern : x ≤ (x / y) ^ (m + 2) := by
      have h1 : 1 + ((m + 2 : ℕ) : ℝ) * (-1 / (a + 1) ^ 2) ≤ (1 + -1 / (a + 1) ^ 2) ^ (m + 2) :=
        one_add_mul_le_pow (by
          have : 1 / (a + 1) ^ 2 ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith)
          rw [neg_div]
          linarith) (m + 2)
      convert h1 using 1
      · simp only [x, a]
        push_cast
        field_simp
        ring
      · congr 1
        simp only [x, y]
        field_simp
        ring
    rw [div_pow, pow_succ', mul_div_assoc, le_mul_iff_one_le_right (by positivity),
      one_le_div (by positivity)] at hbern
    convert hbern using 2
    all_goals
      push_cast [x, y, a]
      ring

/-- `gurvitsFactor` is antitone on `ℕ`. -/
theorem gurvitsFactor_anti {a b : ℕ} (hab : a ≤ b) :
    gurvitsFactor b ≤ gurvitsFactor a :=
  antitone_nat_of_succ_le gurvitsFactor_succ_le hab

/-- Telescoping product of `gurvitsFactor (k + 1)` over `k < n` equals `n! / n^n`. -/
theorem prod_gurvitsFactor_eq_factorial_div_pow (n : ℕ) :
    ∏ i : Fin n, gurvitsFactor (i.val + 1) = (n.factorial : ℝ) / (n : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    rw [ih, gurvitsFactor_succ]
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.factorial_succ (n + 1), Nat.cast_mul, div_pow, pow_succ ((n + 1 + 1 : ℕ) : ℝ)]
      push_cast
      field_simp

/-! ### Bridge between `IsHStable` and `Cslib.ForMathlib.MvPolynomial.IsRealStable` -/

private theorem isNonnegPoly_coeff_finSuccEquiv {n : ℕ} {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hp : IsNonnegPoly p) (k : ℕ) :
    IsNonnegPoly ((MvPolynomial.finSuccEquiv ℝ n p).coeff k) := fun d =>
  (MvPolynomial.finSuccEquiv_coeff_coeff d p k).symm ▸ hp (d.cons k)

private theorem isHomogeneous_coeff_finSuccEquiv {n d : ℕ} {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hdeg : p.IsHomogeneous d) (k : ℕ) :
    ((MvPolynomial.finSuccEquiv ℝ n p).coeff k).IsHomogeneous (d - k) := by
  intro m hm
  rw [MvPolynomial.finSuccEquiv_coeff_coeff] at hm
  have hsum := hdeg hm
  simp only [weight_one_eq_sum, Fin.sum_univ_succ, Finsupp.cons_zero, Finsupp.cons_succ] at hsum ⊢
  omega

private theorem aeval_smul_of_isHomogeneous {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hdeg : p.IsHomogeneous d) (c : ℂ) (z : Fin n → ℂ) :
    MvPolynomial.aeval (fun i => c * z i) p = c ^ d * MvPolynomial.aeval z p := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmdeg : ∑ i : Fin n, m i = d :=
    weight_one_eq_sum m ▸ hdeg (MvPolynomial.mem_support_iff.1 hm)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hmdeg]
  ring

/-- For a homogeneous polynomial `p`, Hurwitz-stability on `{Re > 0}` is equivalent to being
nonzero and real-stable on `{Im > 0}` (via the `90°` rotation `z ↦ ±i z`). -/
theorem isHStable_iff_isRealStable_of_isHomogeneous {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hdeg : p.IsHomogeneous d) :
    IsHStable p ↔ p ≠ 0 ∧ Cslib.ForMathlib.MvPolynomial.IsRealStable p := by
  refine ⟨fun hp => ⟨fun h0 => hp (fun _ => 1) (fun _ => by simp) (by simp [h0]),
      Or.inr fun w hw => right_ne_zero_of_mul <| aeval_smul_of_isHomogeneous hdeg (-Complex.I) w ▸
        hp (fun i => -Complex.I * w i) fun i => by simp [hw i]⟩, ?_⟩
  rintro ⟨hp0, rfl | hrs⟩
  · exact absurd rfl hp0
  · exact fun z hz => right_ne_zero_of_mul <| aeval_smul_of_isHomogeneous hdeg Complex.I z ▸
      hrs (fun i => Complex.I * z i) fun i => by simp [hz i]

/-- **Stability preservation under `p ↦ (∂_{x₀} p)|_{x₀ = 0}`:**
If `p : MvPolynomial (Fin (n + 1)) ℝ` is homogeneous, H-stable, and has nonnegative coefficients,
and its `x₀¹`-slice `(finSuccEquiv ℝ n p).coeff 1` is nonzero, then that slice is H-stable. -/
theorem sliceDeriv_isHStable {n d : ℕ} {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hdeg : p.IsHomogeneous d) (hp_nn : IsNonnegPoly p) (hp : IsHStable p)
    (hq_ne : (MvPolynomial.finSuccEquiv ℝ n p).coeff 1 ≠ 0) :
    IsHStable ((MvPolynomial.finSuccEquiv ℝ n p).coeff 1) :=
  (isHStable_iff_isRealStable_of_isHomogeneous (isHomogeneous_coeff_finSuccEquiv hdeg 1)).2
    ⟨hq_ne, MvPolynomial.isRealStable_coeff_one_finSuccEquiv
      ((isHStable_iff_isRealStable_of_isHomogeneous hdeg).1 hp).2 hp_nn⟩

/-- **Gurvits's single-variable capacity drop inequality:**
For a homogeneous degree-`d` H-stable polynomial `p` with nonnegative coefficients and
`x₀`-degree at most `D`, differentiating in `x₀` and evaluating at `x₀ = 0` drops capacity by at
most the factor `gurvitsFactor D`. -/
theorem gurvits_step {n d D : ℕ} {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hdeg : p.IsHomogeneous d) (hp_nn : IsNonnegPoly p) (hp : IsHStable p)
    (hD : ∀ m, p.coeff m ≠ 0 → m 0 ≤ D) :
    gurvitsFactor D * p.capacity ≤
      ((MvPolynomial.finSuccEquiv ℝ n p).coeff 1).capacity := by
  have hrs := ((isHStable_iff_isRealStable_of_isHomogeneous hdeg).1 hp).2
  cases D with
  | zero =>
    simpa only [gurvitsFactor_zero, Nat.sub_self, pow_zero] using
      MvPolynomial.capacity_step_of_degree_le hrs hp_nn (D := 1) le_rfl
        fun m hm => (hD m hm).trans (Nat.zero_le 1)
  | succ D =>
    simpa only [gurvitsFactor_succ, Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.cast_add,
      Nat.cast_one] using MvPolynomial.capacity_step_of_degree_le hrs hp_nn D.succ_pos hD

/-- **Gurvits's Master Theorem ("One Theorem for All") [Gurvits2008]:**
For every homogeneous degree-`n` H-stable polynomial `p : MvPolynomial (Fin n) ℝ` with nonnegative
coefficients and per-variable degree bounds `D : Fin n → ℕ`, the multilinear coefficient of
`x₀ ⋯ x_{n-1}` satisfies
`p.capacity * ∏ i, gurvitsFactor (min (D i) (n - i)) ≤ p.coeff (1, …, 1)`. -/
theorem gurvits_capacity_lower_bound :
    ∀ {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (D : Fin n → ℕ),
      p.IsHomogeneous n → IsNonnegPoly p → IsHStable p →
      (∀ i d, p.coeff d ≠ 0 → d i ≤ D i) →
      p.capacity * ∏ i : Fin n, gurvitsFactor (min (D i) (n - i.val)) ≤
        p.coeff (Finsupp.equivFunOnFinite.symm fun _ => 1)
  | 0, p, _, _, hp_nn, _, _ => by
    rw [Subsingleton.elim (Finsupp.equivFunOnFinite.symm fun _ => 1) 0,
      ← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
    simpa only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, div_one] using
      MvPolynomial.capacity_le_div_prod hp_nn (x := 0) fun i => i.elim0
  | n + 1, p, D, hdeg, hp_nn, hp, hD => by
    rcases (MvPolynomial.capacity_nonneg hp_nn).eq_or_lt with hcap0 | hcap_pos
    · rw [← hcap0, zero_mul]
      exact hp_nn _
    let q : MvPolynomial (Fin n) ℝ := (MvPolynomial.finSuccEquiv ℝ n p).coeff 1
    have hD0 : ∀ d, p.coeff d ≠ 0 → d 0 ≤ min (D 0) (n + 1) := fun d hd =>
      le_min (hD 0 d hd) <|
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)).trans_eq
          (weight_one_eq_sum d ▸ hdeg hd)
    have hstep : gurvitsFactor (min (D 0) (n + 1)) * p.capacity ≤ q.capacity :=
      gurvits_step hdeg hp_nn hp hD0
    have hq_nn : IsNonnegPoly q := isNonnegPoly_coeff_finSuccEquiv hp_nn 1
    have hq_ne : q ≠ 0 := fun hq0 => by
      have h := MvPolynomial.capacity_le_div_prod hq_nn (x := fun _ => 1) fun _ => one_pos
      have hpos := mul_pos (gurvitsFactor_pos (min (D 0) (n + 1))) hcap_pos
      simp only [hq0, map_zero, Finset.prod_const_one, zero_div] at h hstep
      linarith
    have hih := gurvits_capacity_lower_bound q (fun i => D i.succ)
      (isHomogeneous_coeff_finSuccEquiv hdeg 1) hq_nn (sliceDeriv_isHStable hdeg hp_nn hp hq_ne)
      fun i d hd => by
        rw [MvPolynomial.finSuccEquiv_coeff_coeff] at hd
        simpa only [Finsupp.cons_succ] using hD i.succ (d.cons 1) hd
    rw [MvPolynomial.finSuccEquiv_coeff_coeff, allOnes_cons] at hih
    simp only [Fin.prod_univ_succ, Fin.val_zero, Nat.sub_zero, Fin.val_succ,
      Nat.succ_sub_succ_eq_sub]
    rw [← mul_assoc, mul_comm p.capacity]
    exact (mul_le_mul_of_nonneg_right hstep
      (Finset.prod_nonneg fun _ _ => (gurvitsFactor_pos _).le)).trans hih

/-! ### Additional properties of `Matrix.rowLinearProd` -/

private theorem rowLinearProd_expand {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.rowLinearProd A =
      ∑ f : Fin n → Fin n,
        MvPolynomial.monomial (∑ i : Fin n, Finsupp.single (f i) 1) (∏ i : Fin n, A i (f i)) := by
  rw [Matrix.rowLinearProd, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib, ← map_prod]
  have hX : ∏ i : Fin n, (MvPolynomial.X (f i) : MvPolynomial (Fin n) ℝ) =
      MvPolynomial.monomial (∑ i : Fin n, Finsupp.single (f i) 1) 1 :=
    (MvPolynomial.monomial_sum_one Finset.univ fun i => Finsupp.single (f i) 1).symm
  rw [hX, MvPolynomial.C_mul_monomial, mul_one]

/-- `Matrix.rowLinearProd A` is Hurwitz-stable when `A` is entrywise nonnegative with strictly
positive row sums. -/
theorem rowLinearProd_isHStable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, 0 < ∑ j, A i j) :
    IsHStable (Matrix.rowLinearProd A) := by
  intro z hz
  rw [Matrix.rowLinearProd, map_prod]
  refine Finset.prod_ne_zero_iff.2 fun i _ hzero => ?_
  have hre0 : ∑ j : Fin n, A i j * (z j).re = 0 := by
    simpa only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Complex.coe_algebraMap, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.zero_re] using congrArg Complex.re hzero
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hrow i).ne'
  have hpos : 0 < ∑ j : Fin n, A i j * (z j).re :=
    Finset.sum_pos' (fun j _ => mul_nonneg (hA i j) (hz j).le)
      ⟨j₀, Finset.mem_univ j₀, mul_pos (lt_of_le_of_ne (hA i j₀) hj₀.symm) (hz j₀)⟩
  linarith

/-- Column-support degree bound for `Matrix.rowLinearProd A`. -/
theorem rowLinearProd_degree_le_card_col_support {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (j : Fin n) {d : Fin n →₀ ℕ} (hd : (Matrix.rowLinearProd A).coeff d ≠ 0) :
    d j ≤ (Finset.univ.filter fun i : Fin n => A i j ≠ 0).card := by
  classical
  rw [rowLinearProd_expand, MvPolynomial.coeff_sum] at hd
  obtain ⟨f, _, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [MvPolynomial.coeff_monomial] at hf
  split_ifs at hf with hfd
  · rw [hfd, sum_apply, Finset.card_filter]
    refine Finset.sum_le_sum fun i _ => ?_
    have hne : A i (f i) ≠ 0 := Finset.prod_ne_zero_iff.1 hf i (Finset.mem_univ i)
    rw [Finsupp.single_apply]
    split_ifs <;> grind
  · exact absurd rfl hf

end Cslib.VanDerWaerden

/-! ### Schrijver permanent and bipartite matching lower bounds on `Matrix` and `Equiv` -/

namespace Matrix

open Cslib.VanDerWaerden

/-- **Gurvits–Schrijver sharper lower bound** [Gurvits2008] for a nonnegative integer `n × n`
matrix with constant row and column sums `k ≥ 1`. -/
theorem gurvits_regular_permanent_lower_bound {n k : ℕ} (hk : 1 ≤ k)
    {A : Matrix (Fin n) (Fin n) ℕ} (hrow : ∀ i, ∑ j, A i j = k) (hcol : ∀ j, ∑ i, A i j = k) :
    (k : ℝ) ^ n * ∏ i : Fin n, gurvitsFactor (min k (n - i.val)) ≤ (A.permanent : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set B : Matrix (Fin n) (Fin n) ℝ := (1 / (k : ℝ)) • A.map (Nat.cast : ℕ → ℝ)
  have hB_ds : B ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun _ _ => mul_nonneg (by positivity) (Nat.cast_nonneg _), fun i => ?_, fun j => ?_⟩
    all_goals
      simp only [B, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← Finset.mul_sum,
        ← Nat.cast_sum, hrow, hcol]
      field_simp
  have hB_deg : ∀ j d, (Matrix.rowLinearProd B).coeff d ≠ 0 → d j ≤ k := fun j d hd => by
    refine (rowLinearProd_degree_le_card_col_support B j hd).trans ?_
    rw [Finset.card_filter, ← hcol j]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h
    · exact Nat.pos_of_ne_zero fun h0 => h (by simp [B, h0])
    · exact Nat.zero_le _
  have hmaster := gurvits_capacity_lower_bound (Matrix.rowLinearProd B) (fun _ => k)
    (Matrix.rowLinearProd_isHomogeneous B)
    (Matrix.rowLinearProd_coeff_nonneg fun _ _ => nonneg_of_mem_doublyStochastic hB_ds)
    (rowLinearProd_isHStable (fun _ _ => nonneg_of_mem_doublyStochastic hB_ds)
      fun i => (sum_row_of_mem_doublyStochastic hB_ds i).symm ▸ one_pos)
    hB_deg
  have hperm_B : B.permanent = (1 / (k : ℝ)) ^ n * (A.permanent : ℝ) := by
    rw [Matrix.permanent_smul, Fintype.card_fin]
    simp only [Matrix.permanent, Matrix.map_apply, Nat.cast_sum, Nat.cast_prod]
  rw [Matrix.rowLinearProd_coeff_ones, hperm_B] at hmaster
  have hle := (one_mul _).symm.trans_le <|
    (mul_le_mul_of_nonneg_right (Matrix.one_le_capacity_rowLinearProd hB_ds)
      (Finset.prod_nonneg fun _ _ => (gurvitsFactor_pos _).le)).trans hmaster
  rwa [one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀' (by positivity)] at hle

/-- **Schrijver's permanent lower bound [Schrijver1998]:**
For any `n × n` nonnegative integer matrix with all row and column sums equal to `k ≥ 2`,
`(((k - 1 : ℝ) ^ (k - 1)) / (k : ℝ) ^ (k - 2)) ^ n ≤ (A.permanent : ℝ)`. -/
theorem schrijver_permanent_lower_bound {n k : ℕ} (hk : 2 ≤ k)
    {A : Matrix (Fin n) (Fin n) ℕ} (hrow : ∀ i, ∑ j, A i j = k) (hcol : ∀ j, ∑ i, A i j = k) :
    (((k - 1 : ℝ) ^ (k - 1)) / (k : ℝ) ^ (k - 2)) ^ n ≤ (A.permanent : ℝ) := by
  rw [← mul_gurvitsFactor_eq hk, mul_pow]
  refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans
    (gurvits_regular_permanent_lower_bound (by omega) hrow hcol)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => (gurvitsFactor_pos k).le)
      fun i : Fin n => fun _ => gurvitsFactor_anti (min_le_left k _)

end Matrix

namespace Equiv

/-- **Schrijver's theorem for `k`-regular bipartite graphs [Schrijver1998]:**
Every `k`-regular bipartite graph (`2 ≤ k`) on finite parts `α`, `β` (necessarily of equal size
`n = Fintype.card α`) has at least `(((k - 1 : ℝ) ^ (k - 1)) / (k : ℝ) ^ (k - 2)) ^ n` perfect
matchings. -/
theorem schrijver_card_filter_forall_rel_ge {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (R : α → β → Prop) [DecidableRel R]
    {k : ℕ} (hk : 2 ≤ k)
    (hleft : ∀ a : α, #{b : β | R a b} = k) (hright : ∀ b : β, #{a : α | R a b} = k) :
    (((k - 1 : ℝ) ^ (k - 1)) / (k : ℝ) ^ (k - 2)) ^ Fintype.card α ≤
      (#{e : α ≃ β | ∀ a, R a (e a)} : ℝ) := by
  have hcard : Fintype.card α = Fintype.card β :=
    Nat.eq_of_mul_eq_mul_right (show 0 < k by omega) <| by
      have hsum : ∑ a : α, #{b : β | R a b} = ∑ b : β, #{a : α | R a b} := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      simpa only [hleft, hright, Finset.sum_const, Finset.card_univ, smul_eq_mul] using hsum
  set n := Fintype.card α
  let eα : Fin n ≃ α := (Fintype.equivFin α).symm
  let eβ : Fin n ≃ β := (Fintype.equivFinOfCardEq hcard.symm).symm
  let A : Matrix (Fin n) (Fin n) ℕ := Matrix.of fun i j => if R (eα i) (eβ j) then 1 else 0
  have hrow (i : Fin n) : ∑ j : Fin n, A i j = k := by
    simp only [A, Matrix.of_apply]
    rw [eβ.sum_comp fun b => if R (eα i) b then 1 else 0, ← Finset.card_filter, hleft]
  have hcol (j : Fin n) : ∑ i : Fin n, A i j = k := by
    simp only [A, Matrix.of_apply]
    rw [eα.sum_comp fun a => if R a (eβ j) then 1 else 0, ← Finset.card_filter, hright]
  have hperm_eq : A.permanent = #{e : α ≃ β | ∀ a, R a (e a)} := by
    have hle1 (i j : Fin n) : A i j ≤ 1 := by
      dsimp only [A, Matrix.of_apply]
      split_ifs <;> omega
    rw [Matrix.permanent_eq_card_filter_of_le_one hle1, ← Fintype.card_subtype,
      ← Fintype.card_subtype]
    refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.equivCongr eα eβ) fun σ => ?_)
    simp only [A, Matrix.of_apply, ite_eq_left_iff, Nat.zero_ne_one, imp_false, not_not,
      Equiv.equivCongr, Equiv.coe_fn_mk, Equiv.trans_apply]
    exact eα.forall_congr fun i => by rw [Equiv.symm_apply_apply]
  simpa only [hperm_eq] using Matrix.schrijver_permanent_lower_bound (A := A) hk hrow hcol

end Equiv
