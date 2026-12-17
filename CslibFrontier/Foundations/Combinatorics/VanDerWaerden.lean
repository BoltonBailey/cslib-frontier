/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Mathlib/Combinatorics/)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.RealStable
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import CslibFrontier.Foundations.Data.Matrix.Permanent.Blocks
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Multiset.Fintype
import Mathlib.Tactic.ComputeDegree
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Polynomial

/-!
# Van der Waerden's conjecture via Gurvits's capacity proof

For every `n × n` doubly stochastic real matrix `A`, the permanent satisfies

`n! / n ^ n ≤ A.permanent`,

with equality for the uniform doubly stochastic matrix `A i j = 1 / n`. This was conjectured by
van der Waerden and first proved by Egorychev [Egorychev1981] and Falikman [Falikman1981].

This file formalizes Gurvits's proof via real-stable polynomials and polynomial capacity
[Gurvits2008], following the exposition of Laurent and Schrijver [LaurentSchrijver2010]:

1. A real multivariate polynomial `p` is *real-stable*
   (`Cslib.ForMathlib.MvPolynomial.IsRealStable`) if either
   `p = 0` or `p(z) ≠ 0` whenever every coordinate `z_i` lies in the open upper half-plane
   `{z : ℂ | 0 < z.im}`.
2. Its *capacity* (`MvPolynomial.capacity`) is
   `inf { p(x) / ∏ i, x i | ∀ i, 0 < x i }`.
3. For any homogeneous degree-`n` real-stable polynomial `p` in `n` variables with nonnegative
   coefficients, Gurvits's theorem (`MvPolynomial.factorial_div_pow_mul_capacity_le_coeff`) shows
   `(n! / n ^ n) * p.capacity ≤ p.coeff (1, …, 1)` by induction on `n`: differentiating in `X 0`
   and setting `X 0 = 0` preserves real stability (via univariate Gauss–Lucas and the maximum
   modulus principle) and multiplies the capacity by at least `((n - 1) / n) ^ (n - 1)` (by AM-GM
   on the all-real nonpositive roots of `t ↦ p(t, x)`).
4. Applying Gurvits's theorem to `p_A(x) = ∏ i, ∑ j, A i j * x j` for a doubly stochastic matrix
   `A` gives `p_A.coeff (1, …, 1) = A.permanent` and `1 ≤ p_A.capacity` (by weighted AM-GM),
   yielding van der Waerden's lower bound (`Matrix.factorial_div_pow_le_permanent`).

## Main definitions

* `MvPolynomial.capacity`: capacity `inf_{x > 0} p(x) / ∏ i, x i` of a multivariate polynomial.

## Main results

* `MvPolynomial.capacity_le_div_prod`, `MvPolynomial.le_capacity_of_forall`: characterization of
  polynomial capacity for polynomials with nonnegative coefficients.
* `MvPolynomial.factorial_div_pow_mul_capacity_le_coeff`: Gurvits's capacity lower bound for
  homogeneous degree-`n` real-stable polynomials with nonnegative coefficients.
* `Matrix.factorial_div_pow_le_permanent`: van der Waerden's lower bound for doubly stochastic
  matrices.
* `Matrix.permanent_uniform_eq_factorial_div_pow`: equality for the uniform doubly stochastic matrix
  `A i j = 1 / n`.

## References

* [G. P. Egorychev, *The solution of van der Waerden's problem for permanents*][Egorychev1981]
* [D. I. Falikman, *Proof of the van der Waerden conjecture regarding the permanent of a doubly
  stochastic matrix*][Falikman1981]
* [L. Gurvits, *Van der Waerden/Schrijver–Valiant like conjectures and stable (aka hyperbolic)
  homogeneous polynomials: one theorem for all*][Gurvits2008]
* [M. Laurent and A. Schrijver, *On Leonid Gurvits's proof for permanents*][LaurentSchrijver2010]
-/

public section

open Finset Filter Topology
open Cslib.ForMathlib.MvPolynomial (IsRealStable)

namespace MvPolynomial

/-- The *capacity* of a real multivariate polynomial `p`:
`inf { p(x) / ∏ i, x i | ∀ i, 0 < x i }`. -/
@[expose] noncomputable def capacity {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℝ) : ℝ :=
  sInf {y : ℝ | ∃ x : σ → ℝ, (∀ i, 0 < x i) ∧ y = MvPolynomial.eval x p / ∏ i, x i}

private theorem eval_nonneg_of_coeff_nonneg {σ : Type*} {p : MvPolynomial σ ℝ}
    (hp : ∀ m, 0 ≤ p.coeff m) {x : σ → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ MvPolynomial.eval x p := by
  rw [eval_eq]
  exact Finset.sum_nonneg fun m _ =>
    mul_nonneg (hp m) (Finset.prod_nonneg fun i _ => pow_nonneg (hx i) _)

private theorem eval_pos_of_coeff_nonneg {σ : Type*} {p : MvPolynomial σ ℝ}
    (hp : ∀ m, 0 ≤ p.coeff m) (hp0 : p ≠ 0) {x : σ → ℝ} (hx : ∀ i, 0 < x i) :
    0 < MvPolynomial.eval x p := by
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, m₀ ∈ p.support := Finset.ne_empty_iff_nonempty.1 (by simp [hp0])
  have hcpos : 0 < p.coeff m₀ :=
    lt_of_le_of_ne (hp m₀) (Ne.symm (MvPolynomial.mem_support_iff.1 hm₀))
  rw [eval_eq]
  refine Finset.sum_pos' (fun m _ => mul_nonneg (hp m)
      (Finset.prod_nonneg fun i _ => pow_nonneg (hx i).le _))
    ⟨m₀, hm₀, mul_pos hcpos (Finset.prod_pos fun i _ => pow_pos (hx i) _)⟩

private theorem capacity_set_nonempty {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℝ) :
    {y : ℝ | ∃ x : σ → ℝ, (∀ i, 0 < x i) ∧ y = MvPolynomial.eval x p / ∏ i, x i}.Nonempty :=
  ⟨MvPolynomial.eval (fun _ => 1) p / ∏ _ : σ, (1 : ℝ), fun _ => 1, fun _ => one_pos, rfl⟩

private theorem capacity_set_bddBelow {σ : Type*} [Fintype σ] {p : MvPolynomial σ ℝ}
    (hp : ∀ m, 0 ≤ p.coeff m) :
    BddBelow {y : ℝ | ∃ x : σ → ℝ, (∀ i, 0 < x i) ∧ y = MvPolynomial.eval x p / ∏ i, x i} := by
  refine ⟨0, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  exact div_nonneg (eval_nonneg_of_coeff_nonneg hp fun i => (hx i).le)
    (Finset.prod_nonneg fun i _ => (hx i).le)

/-- For a polynomial with nonnegative coefficients, its capacity is at most `p(x) / ∏ i, x i` for
every strictly positive point `x`. -/
theorem capacity_le_div_prod {σ : Type*} [Fintype σ] {p : MvPolynomial σ ℝ}
    (hp : ∀ m, 0 ≤ p.coeff m) {x : σ → ℝ} (hx : ∀ i, 0 < x i) :
    p.capacity ≤ MvPolynomial.eval x p / ∏ i, x i :=
  csInf_le (capacity_set_bddBelow hp) ⟨x, hx, rfl⟩

/-- Lower bound on `p.capacity`: if `c * ∏ i, x i ≤ p(x)` for every strictly positive point `x`,
then `c ≤ p.capacity`. -/
theorem le_capacity_of_forall {σ : Type*} [Fintype σ] {p : MvPolynomial σ ℝ} {c : ℝ}
    (h : ∀ x : σ → ℝ, (∀ i, 0 < x i) → c * ∏ i, x i ≤ MvPolynomial.eval x p) :
    c ≤ p.capacity := by
  refine le_csInf (capacity_set_nonempty p) ?_
  rintro y ⟨x, hx, rfl⟩
  exact (le_div_iff₀ (Finset.prod_pos fun i _ => hx i)).2 (h x hx)

/-- Capacity of a polynomial with nonnegative coefficients is nonnegative. -/
theorem capacity_nonneg {σ : Type*} [Fintype σ] {p : MvPolynomial σ ℝ}
    (hp : ∀ m, 0 ≤ p.coeff m) : 0 ≤ p.capacity :=
  le_capacity_of_forall fun x hx => by
    rw [zero_mul]
    exact eval_nonneg_of_coeff_nonneg hp fun i => (hx i).le

private theorem capacity_zero {σ : Type*} [Fintype σ] : (0 : MvPolynomial σ ℝ).capacity = 0 := by
  apply le_antisymm
  · have h := capacity_le_div_prod (p := (0 : MvPolynomial σ ℝ)) (fun _ => le_rfl)
      (x := fun _ => 1) (fun _ => one_pos)
    simpa using h
  · exact capacity_nonneg fun _ => le_rfl

/-! ### Preservation of real stability under `p ↦ (finSuccEquiv ℝ n p).coeff 1` -/

/-- Auxiliary polynomial `s ↦ aeval (fun j => (w j).re + s * (w j).im) q` along the ray through
`w : Fin n → ℂ`. -/
private noncomputable def rayPoly {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (w : Fin n → ℂ) :
    Polynomial ℂ :=
  MvPolynomial.aeval
    (fun j => Polynomial.C ((w j).re : ℂ) + Polynomial.C ((w j).im : ℂ) * Polynomial.X) q

private theorem eval_rayPoly {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (w : Fin n → ℂ) (s : ℂ) :
    (rayPoly q w).eval s =
      MvPolynomial.aeval (fun j => ((w j).re : ℂ) + ((w j).im : ℂ) * s) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [rayPoly]
  | add p q hp hq =>
    simp only [rayPoly, map_add, Polynomial.eval_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p j hp =>
    simp only [rayPoly, map_mul, Polynomial.eval_mul, aeval_X, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X] at hp ⊢
    rw [hp]

private theorem rayPoly_natDegree_le {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (w : Fin n → ℂ) :
    (rayPoly q w).natDegree ≤ q.totalDegree := by
  have hsum : rayPoly q w =
      ∑ m ∈ q.support, Polynomial.C ((q.coeff m : ℝ) : ℂ) *
        ∏ j ∈ m.support,
          (Polynomial.C ((w j).re : ℂ) + Polynomial.C ((w j).im : ℂ) * Polynomial.X) ^ (m j) := by
    conv_lhs => rw [q.as_sum]
    simp only [rayPoly, map_sum, MvPolynomial.aeval_monomial, Finsupp.prod]
    refine Finset.sum_congr rfl fun m _ => ?_
    rfl
  rw [hsum]
  refine (Polynomial.natDegree_sum_le _ _).trans ((Finset.fold_max_le q.totalDegree).2
    ⟨Nat.zero_le _, fun m hm => ?_⟩)
  change (Polynomial.C ((q.coeff m : ℝ) : ℂ) *
      ∏ j ∈ m.support,
        (Polynomial.C ((w j).re : ℂ) +
          Polynomial.C ((w j).im : ℂ) * Polynomial.X) ^ (m j)).natDegree ≤
    q.totalDegree
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have h1 : ∀ j ∈ m.support,
      ((Polynomial.C ((w j).re : ℂ) + Polynomial.C ((w j).im : ℂ) * Polynomial.X) ^
        (m j)).natDegree ≤ m j := fun j _ => by
    compute_degree!
  exact (Finset.sum_le_sum h1).trans
    (Finset.le_sup (f := fun d : Fin n →₀ ℕ => d.sum fun _ e => e) hm)

private theorem rayPoly_ne_zero {n : ℕ} {q : MvPolynomial (Fin n) ℝ}
    (hq : ∀ m, 0 ≤ q.coeff m) (hq0 : q ≠ 0) {w : Fin n → ℂ} (hw : ∀ j, 0 < (w j).im) :
    rayPoly q w ≠ 0 := by
  let s : ℝ := (∑ j : Fin n, |(w j).re| / (w j).im) + 1
  have hx : ∀ j : Fin n, 0 < (w j).re + (w j).im * s := by
    intro j
    have hdiv : |(w j).re| / (w j).im ≤ ∑ i : Fin n, |(w i).re| / (w i).im :=
      Finset.single_le_sum (f := fun i : Fin n => |(w i).re| / (w i).im)
        (fun i _ => div_nonneg (abs_nonneg _) (hw i).le) (Finset.mem_univ j)
    have h1 : |(w j).re| < (w j).im * s := by
      have : |(w j).re| / (w j).im < s := by linarith
      linarith [(div_lt_iff₀ (hw j)).1 this]
    linarith [neg_abs_le (w j).re]
  intro hzero
  have hev := eval_rayPoly q w (s : ℂ)
  rw [hzero, Polynomial.eval_zero] at hev
  have hreal : MvPolynomial.aeval (fun j => ((w j).re : ℂ) + ((w j).im : ℂ) * (s : ℂ)) q =
      ((MvPolynomial.eval (fun j => (w j).re + (w j).im * s) q : ℝ) : ℂ) := by
    have hpt : (fun j : Fin n => ((w j).re : ℂ) + ((w j).im : ℂ) * (s : ℂ)) =
        fun j => (((w j).re + (w j).im * s : ℝ) : ℂ) := by
      funext j; push_cast; rfl
    rw [hpt]
    exact (MvPolynomial.eval₂_comp (algebraMap ℝ ℂ) _ _).symm
  rw [hreal] at hev
  have hpos := eval_pos_of_coeff_nonneg hq hq0 hx
  exact hpos.ne' (Complex.ofReal_eq_zero.1 hev.symm)

private theorem aeval_finSuccEquiv {n : ℕ} (z : ℂ) (w : Fin n → ℂ)
    (p : MvPolynomial (Fin (n + 1)) ℝ) :
    MvPolynomial.aeval (Fin.cons z w) p =
      (Polynomial.map (MvPolynomial.aeval w).toRingHom (finSuccEquiv ℝ n p)).eval z := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [finSuccEquiv_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [finSuccEquiv_X_zero, hp]
    · simp [finSuccEquiv_X_succ, hp]

private theorem eval_rayPoly_I {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (w : Fin n → ℂ) :
    (rayPoly q w).eval Complex.I = MvPolynomial.aeval w q := by
  rw [eval_rayPoly]
  have hfn : (fun j : Fin n => ((w j).re : ℂ) + ((w j).im : ℂ) * Complex.I) = w :=
    funext fun j => Complex.re_add_im (w j)
  rw [hfn]

private theorem rayPoly_coeff_finSuccEquiv_natDegree_le {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) ℝ) (w : Fin n → ℂ) (k : ℕ) :
    (rayPoly ((finSuccEquiv ℝ n p).coeff k) w).natDegree ≤ p.totalDegree := by
  refine (rayPoly_natDegree_le _ _).trans ?_
  by_cases hk : (finSuccEquiv ℝ n p).coeff k = 0
  · simp [hk]
  · have hle := totalDegree_coeff_finSuccEquiv_add_le p k hk
    omega

private theorem natDegree_sum_C_mul_rayPoly_le {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) ℝ) (w : Fin n → ℂ) (d : ℕ) (a : ℕ → ℂ) :
    (∑ k ∈ Finset.range (d + 1),
      Polynomial.C (a k) * rayPoly ((finSuccEquiv ℝ n p).coeff k) w).natDegree ≤ p.totalDegree :=
  (Polynomial.natDegree_sum_le _ _).trans
    ((Finset.fold_max_le p.totalDegree).2 ⟨Nat.zero_le _, fun k _ =>
      (Polynomial.natDegree_C_mul_le _ _).trans
        (rayPoly_coeff_finSuccEquiv_natDegree_le p w k)⟩)

private theorem coeff_sum_C_mul_rayPoly {n : ℕ}
    (p : MvPolynomial (Fin (n + 1)) ℝ) (w : Fin n → ℂ) (d : ℕ) (a : ℕ → ℂ) (m : ℕ) :
    (∑ k ∈ Finset.range (d + 1),
      Polynomial.C (a k) * rayPoly ((finSuccEquiv ℝ n p).coeff k) w).coeff m =
      ∑ k ∈ Finset.range (d + 1), a k * (rayPoly ((finSuccEquiv ℝ n p).coeff k) w).coeff m := by
  change Polynomial.lcoeff ℂ m _ = _
  simp only [map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]

/-- Setting `X 0 = 0` preserves real stability for polynomials with nonnegative coefficients. -/
private theorem isRealStable_coeff_zero {n : ℕ} {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hs : IsRealStable p) (hnn : ∀ m, 0 ≤ p.coeff m) :
    IsRealStable ((finSuccEquiv ℝ n p).coeff 0) := by
  set q := (finSuccEquiv ℝ n p).coeff 0
  by_cases hq0 : q = 0
  · exact Or.inl hq0
  rcases hs with rfl | hs
  · simp [q] at hq0
  refine Or.inr fun w hw => ?_
  set F : Polynomial (MvPolynomial (Fin n) ℝ) := finSuccEquiv ℝ n p
  let P : ℝ → Polynomial ℂ := fun ε =>
    ∑ k ∈ Finset.range (F.natDegree + 1),
      Polynomial.C ((Complex.I * (ε : ℂ)) ^ k) * rayPoly (F.coeff k) w
  have hq_nn : ∀ m, 0 ≤ q.coeff m := fun m => by
    rw [finSuccEquiv_coeff_coeff]; exact hnn _
  have hP_eval : ∀ ε (s : ℂ), (P ε).eval s =
      MvPolynomial.aeval (Fin.cons (Complex.I * (ε : ℂ))
        (fun j => ((w j).re : ℂ) + ((w j).im : ℂ) * s)) p := by
    intro ε s
    rw [aeval_finSuccEquiv,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le))]
    change Polynomial.evalRingHom s (P ε) = _
    simp only [P, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      eval_rayPoly, Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hP_no : ∀ ε > 0, ∀ s : ℂ, 0 < s.im → (P ε).eval s ≠ 0 := by
    intro ε hε s hs_im
    rw [hP_eval]
    refine hs _ (Fin.forall_iff_succ.2 ⟨by simp [hε], fun j => ?_⟩)
    simp only [Fin.cons_succ, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
      Complex.ofReal_re, zero_mul, add_zero]
    exact mul_pos (hw j) hs_im
  have hP_lim : ∀ m, Tendsto (fun ε => (P ε).coeff m) (𝓝[>] 0) (𝓝 ((rayPoly q w).coeff m)) := by
    intro m
    simp_rw [show ∀ ε : ℝ, (P ε).coeff m = _ from fun ε => coeff_sum_C_mul_rayPoly p w _ _ m,
      Finset.sum_range_succ']
    have hzero_lim : Tendsto (fun ε : ℝ =>
        ∑ k ∈ Finset.range F.natDegree,
          (Complex.I * (ε : ℂ)) ^ (k + 1) * (rayPoly (F.coeff (k + 1)) w).coeff m)
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using
        tendsto_finsetSum (Finset.range F.natDegree) (a := fun _ => (0 : ℂ)) fun k _ => by
          have ht : Tendsto (fun ε : ℝ => Complex.I * (ε : ℂ)) (𝓝[>] 0) (𝓝 0) := by
            have hof : Tendsto Complex.ofReal (𝓝[>] (0 : ℝ)) (𝓝 0) :=
              (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
            simpa using hof.const_mul Complex.I
          have hpow : Tendsto (fun ε : ℝ => (Complex.I * (ε : ℂ)) ^ (k + 1)) (𝓝[>] 0) (𝓝 0) := by
            simpa [zero_pow (Nat.succ_ne_zero k)] using ht.pow (k + 1)
          simpa only [zero_mul] using hpow.mul_const _
    simpa [q] using hzero_lim.add tendsto_const_nhds
  have hne := Cslib.RealStable.polynomial_hurwitz_upperHalf
    (rayPoly_ne_zero hq_nn hq0 hw)
    (Filter.Eventually.of_forall fun _ => natDegree_sum_C_mul_rayPoly_le p w F.natDegree _)
    hP_lim (eventually_nhdsWithin_of_forall hP_no) Complex.I (by simp)
  rwa [eval_rayPoly_I] at hne

/-- The leading `X 0`-coefficient of a real-stable nonnegative-coefficient polynomial does not
vanish on the open upper half-plane (when nonzero). -/
private theorem leadingCoeff_finSuccEquiv_ne_zero {n : ℕ} {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hs : IsRealStable p) (hnn : ∀ m, 0 ≤ p.coeff m) (hp0 : p ≠ 0)
    {w : Fin n → ℂ} (hw : ∀ j, 0 < (w j).im) :
    MvPolynomial.aeval w (finSuccEquiv ℝ n p).leadingCoeff ≠ 0 := by
  rcases hs with rfl | hs
  · exact absurd rfl hp0
  set F : Polynomial (MvPolynomial (Fin n) ℝ) := finSuccEquiv ℝ n p
  set d : ℕ := F.natDegree
  set c : MvPolynomial (Fin n) ℝ := F.coeff d
  have hc0 : c ≠ 0 := by
    change F.leadingCoeff ≠ 0
    exact Polynomial.leadingCoeff_ne_zero.2 fun h => hp0 ((finSuccEquiv ℝ n).map_eq_zero_iff.1 h)
  have hc_nn : ∀ m, 0 ≤ c.coeff m := fun m => by
    rw [finSuccEquiv_coeff_coeff]; exact hnn _
  let P : ℝ → Polynomial ℂ := fun ε =>
    ∑ k ∈ Finset.range (d + 1),
      Polynomial.C ((-Complex.I * (ε : ℂ)) ^ (d - k)) * rayPoly (F.coeff k) w
  have hP_no : ∀ ε > 0, ∀ s : ℂ, 0 < s.im → (P ε).eval s ≠ 0 := by
    intro ε hε s hs_im
    have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
    have hIε : -Complex.I * (ε : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hεc
    have hinv_eq : (-Complex.I * (ε : ℂ))⁻¹ = Complex.I * ((ε⁻¹ : ℝ) : ℂ) := by
      rw [Complex.ofReal_inv]
      apply inv_eq_of_mul_eq_one_right
      calc (-Complex.I * (ε : ℂ)) * (Complex.I * (ε : ℂ)⁻¹)
          = -(Complex.I * Complex.I) * ((ε : ℂ) * (ε : ℂ)⁻¹) := by ring
        _ = 1 := by simp [Complex.I_mul_I, hεc]
    have hev : (P ε).eval s =
        (-Complex.I * (ε : ℂ)) ^ d *
          MvPolynomial.aeval (Fin.cons ((-Complex.I * (ε : ℂ))⁻¹)
            (fun j => ((w j).re : ℂ) + ((w j).im : ℂ) * s)) p := by
      rw [aeval_finSuccEquiv,
        Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le))]
      change Polynomial.evalRingHom s (P ε) = _
      simp only [P, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        eval_rayPoly, Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkd : k ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hpow : (-Complex.I * (ε : ℂ)) ^ d * ((-Complex.I * (ε : ℂ))⁻¹) ^ k =
          (-Complex.I * (ε : ℂ)) ^ (d - k) := by
        rw [inv_pow, ← div_eq_mul_inv, pow_sub₀ _ hIε hkd, div_eq_mul_inv]
      rw [← mul_assoc, mul_comm ((-Complex.I * (ε : ℂ)) ^ d), mul_assoc, hpow, mul_comm]
    rw [hev]
    refine mul_ne_zero (pow_ne_zero d hIε) (hs _ (Fin.forall_iff_succ.2 ⟨?_, fun j => ?_⟩))
    · simp only [Fin.cons_zero, hinv_eq, Complex.mul_im, Complex.I_re, Complex.ofReal_im,
        mul_zero, Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
      exact inv_pos.2 hε
    · simp only [Fin.cons_succ, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
        Complex.ofReal_re, zero_mul, add_zero]
      exact mul_pos (hw j) hs_im
  have hP_lim : ∀ m, Tendsto (fun ε => (P ε).coeff m) (𝓝[>] 0) (𝓝 ((rayPoly c w).coeff m)) := by
    intro m
    simp_rw [show ∀ ε : ℝ, (P ε).coeff m = _ from fun ε => coeff_sum_C_mul_rayPoly p w _ _ m,
      Finset.sum_range_succ]
    have hzero_lim : Tendsto (fun ε : ℝ =>
        ∑ k ∈ Finset.range d,
          (-Complex.I * (ε : ℂ)) ^ (d - k) * (rayPoly (F.coeff k) w).coeff m)
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using
        tendsto_finsetSum (Finset.range d) (a := fun _ => (0 : ℂ)) fun k hk => by
          have hsub_ne : d - k ≠ 0 := by have := Finset.mem_range.1 hk; omega
          have ht : Tendsto (fun ε : ℝ => -Complex.I * (ε : ℂ)) (𝓝[>] 0) (𝓝 0) := by
            have hof : Tendsto Complex.ofReal (𝓝[>] (0 : ℝ)) (𝓝 0) :=
              (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
            simpa using hof.const_mul (-Complex.I)
          have hpow :
              Tendsto (fun ε : ℝ => (-Complex.I * (ε : ℂ)) ^ (d - k)) (𝓝[>] 0) (𝓝 0) := by
            simpa [zero_pow hsub_ne] using ht.pow (d - k)
          simpa only [zero_mul] using hpow.mul_const _
    simpa [c] using hzero_lim.add tendsto_const_nhds
  have hne := Cslib.RealStable.polynomial_hurwitz_upperHalf
    (rayPoly_ne_zero hc_nn hc0 hw)
    (Filter.Eventually.of_forall fun _ => natDegree_sum_C_mul_rayPoly_le p w d _)
    hP_lim (eventually_nhdsWithin_of_forall hP_no) Complex.I (by simp)
  rwa [eval_rayPoly_I] at hne

/-- The partial derivative `pderiv 0 p` preserves real stability for polynomials with nonnegative
coefficients. -/
private theorem isRealStable_pderiv_zero {n : ℕ} {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hs : IsRealStable p) (hnn : ∀ m, 0 ≤ p.coeff m) :
    IsRealStable (pderiv 0 p) := by
  by_cases hpd : pderiv 0 p = 0
  · exact Or.inl hpd
  have hp0 : p ≠ 0 := by rintro rfl; exact hpd (map_zero _)
  rcases hs with rfl | hs_ne
  · exact absurd rfl hp0
  refine Or.inr fun z hz => ?_
  set w : Fin n → ℂ := fun j => z j.succ
  have hw : ∀ j, 0 < (w j).im := fun j => hz j.succ
  set F : Polynomial (MvPolynomial (Fin n) ℝ) := finSuccEquiv ℝ n p
  set f : Polynomial ℂ := Polynomial.map (MvPolynomial.aeval w).toRingHom F
  have hfin_eq : Fin.cons (z 0) w = z := by
    funext i; refine Fin.cases rfl (fun _ => rfl) i
  have hf_no : ∀ t : ℂ, 0 < t.im → f.eval t ≠ 0 := by
    intro t ht
    have h1 := aeval_finSuccEquiv t w p
    rw [← h1]
    exact hs_ne _ (Fin.forall_iff_succ.2 ⟨ht, hw⟩)
  have hd_pos : 1 ≤ F.natDegree := by
    by_contra hlt
    have hd0 : F.natDegree = 0 := by omega
    have hdeg0 : degreeOf 0 p = 0 := by rwa [← natDegree_finSuccEquiv]
    apply hpd
    ext m
    rw [coeff_pderiv]
    have hm0 : p.coeff (m + Finsupp.single (0 : Fin (n + 1)) 1) = 0 := by
      by_contra hne
      have hmem : m + Finsupp.single (0 : Fin (n + 1)) 1 ∈ p.support :=
        MvPolynomial.mem_support_iff.2 hne
      have hle :
          ((m + Finsupp.single (0 : Fin (n + 1)) 1 : Fin (n + 1) →₀ ℕ) 0) ≤ degreeOf 0 p := by
        rw [degreeOf_eq_sup]
        exact Finset.le_sup (f := fun s : Fin (n + 1) →₀ ℕ => s 0) hmem
      simp [hdeg0] at hle
    simp [hm0]
  have hlead_ne : MvPolynomial.aeval w F.leadingCoeff ≠ 0 :=
    leadingCoeff_finSuccEquiv_ne_zero (Or.inr hs_ne) hnn hp0 hw
  have hf_deriv_ne : f.derivative ≠ 0 := by
    intro hdz
    have hcoeff := congrArg (fun q : Polynomial ℂ => q.coeff (F.natDegree - 1)) hdz
    rw [Polynomial.coeff_zero, Polynomial.coeff_derivative, Nat.sub_add_cancel hd_pos] at hcoeff
    have hcf : f.coeff F.natDegree = MvPolynomial.aeval w F.leadingCoeff := by
      rw [Polynomial.leadingCoeff, Polynomial.coeff_map]; rfl
    have hcast : ((F.natDegree - 1 : ℕ) : ℂ) + 1 = (F.natDegree : ℂ) := by
      exact_mod_cast Nat.sub_add_cancel hd_pos
    rw [hcf, hcast, mul_comm] at hcoeff
    have hnat_ne : (F.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    exact hlead_ne ((mul_eq_zero.1 hcoeff).resolve_left hnat_ne)
  have hderiv_eval : f.derivative.eval (z 0) = MvPolynomial.aeval z (pderiv 0 p) := by
    have hmap : (finSuccEquiv ℝ n (pderiv 0 p)) = F.derivative := by
      ext k m
      rw [finSuccEquiv_coeff_coeff, coeff_pderiv, Polynomial.coeff_derivative]
      have hC : ((k : MvPolynomial (Fin n) ℝ) + 1) = MvPolynomial.C ((k + 1 : ℕ) : ℝ) := by
        simp
      rw [hC, mul_comm (F.coeff (k + 1)), MvPolynomial.coeff_C_mul, finSuccEquiv_coeff_coeff]
      have hcons : m.cons (k + 1) = m.cons k + Finsupp.single 0 1 := by
        ext i; refine Fin.cases (by simp) (fun j => by simp) i
      rw [hcons]
      simp [mul_comm]
    rw [← hfin_eq, aeval_finSuccEquiv, hmap, Polynomial.derivative_map, Fin.cons_zero]
  rw [← hderiv_eval]
  exact Cslib.RealStable.gaussLucas_upperHalf hf_no hf_deriv_ne (hz 0)

/-- The operator `p ↦ (finSuccEquiv ℝ n p).coeff 1` (i.e. `(∂p / ∂X_0)|_{X_0 = 0}`) preserves real
stability for polynomials with nonnegative coefficients. -/
theorem isRealStable_coeff_one_finSuccEquiv {n : ℕ} {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hs : IsRealStable p) (hnn : ∀ m, 0 ≤ p.coeff m) :
    IsRealStable ((finSuccEquiv ℝ n p).coeff 1) := by
  have heq : (finSuccEquiv ℝ n p).coeff 1 = (finSuccEquiv ℝ n (pderiv 0 p)).coeff 0 := by
    ext m
    rw [finSuccEquiv_coeff_coeff, finSuccEquiv_coeff_coeff, coeff_pderiv]
    have hcons : m.cons 1 = m.cons 0 + Finsupp.single 0 1 := by
      ext i; refine Fin.cases (by simp) (fun j => by simp) i
    simp [hcons]
  rw [heq]
  exact isRealStable_coeff_zero (isRealStable_pderiv_zero hs hnn) fun m => by
    rw [coeff_pderiv]
    exact mul_nonneg (hnn _) (by positivity)

/-! ### Real-rootedness of univariate slices and univariate Gurvits inequality -/

/-- For a nonzero real-stable polynomial `p` with nonnegative coefficients and strictly positive
`x : Fin n → ℝ`, the univariate slice `t ↦ p(t, x)` splits over `ℝ` with all roots nonpositive. -/
private theorem slice_splits_nonpos_roots {n : ℕ} {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hs : IsRealStable p) (hnn : ∀ m, 0 ≤ p.coeff m) (hp0 : p ≠ 0)
    {x : Fin n → ℝ} (hx : ∀ j, 0 < x j) :
    let g := Polynomial.map (MvPolynomial.eval x) (finSuccEquiv ℝ n p)
    g ≠ 0 ∧ g.Splits ∧ ∀ r ∈ g.roots, r ≤ 0 := by
  intro g
  have hg_nn : ∀ k, 0 ≤ g.coeff k := fun k => by
    rw [Polynomial.coeff_map]
    exact eval_nonneg_of_coeff_nonneg (fun m => by rw [finSuccEquiv_coeff_coeff]; exact hnn _)
      fun j => (hx j).le
  have hg_ne : g ≠ 0 := by
    intro h0
    have hev : g.eval 1 = MvPolynomial.eval (Fin.cons 1 x) p := (eval_eq_eval_mv_eval' x 1 p).symm
    rw [h0, Polynomial.eval_zero] at hev
    have hpos := eval_pos_of_coeff_nonneg hnn hp0 (x := Fin.cons 1 x) fun i => by
      refine Fin.cases ?_ ?_ i
      · exact one_pos
      · exact hx
    linarith
  have hg_eq : g = Cslib.RealStable.mvLine p 0 (Fin.cons 0 x) := by
    refine Polynomial.funext fun t => ?_
    rw [← eval_eq_eval_mv_eval' x t p, Cslib.RealStable.eval_mvLine]
    refine congrArg (MvPolynomial.eval · p) (funext fun i => ?_)
    cases i using Fin.cases <;> simp
  have hsplits : g.Splits := hg_eq ▸ Cslib.RealStable.splits_of_upperHalf_ne_zero
    (Cslib.RealStable.mvLine_upperHalf_ne_zero hs 0 (Fin.cons 0 x) (hg_eq ▸ hg_ne))
  refine ⟨hg_ne, hsplits, fun r hr => ?_⟩
  by_contra hpos
  push Not at hpos
  have hr0 : g.eval r = 0 := (Polynomial.mem_roots hg_ne).1 hr
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, k₀ ∈ g.support := Finset.ne_empty_iff_nonempty.1 (by simp [hg_ne])
  have hcpos : 0 < g.coeff k₀ :=
    lt_of_le_of_ne (hg_nn k₀) (Ne.symm (Polynomial.mem_support_iff.1 hk₀))
  have hev_pos : 0 < g.eval r := by
    rw [Polynomial.eval_eq_sum]
    exact Finset.sum_pos' (fun k _ => mul_nonneg (hg_nn k) (pow_nonneg hpos.le k))
      ⟨k₀, hk₀, mul_pos hcpos (pow_pos hpos k₀)⟩
  linarith

/-- **AM-GM**, padded to `m` factors: for a multiset `s` of at most `m` nonnegative reals and
`t ≥ 0`, `∏ x ∈ s, (1 + x * t) ≤ (1 + (∑ x ∈ s, x) * t / m) ^ m`. -/
private theorem prod_one_add_mul_le_pow {s : Multiset ℝ} {m : ℕ} {t : ℝ} (hs : ∀ x ∈ s, 0 ≤ x)
    (ht : 0 ≤ t) (hm : 0 < m) (hcard : Multiset.card s ≤ m) :
    (s.map fun x => 1 + x * t).prod ≤ (1 + s.sum * t / m) ^ m := by
  -- Pad `s` with zeros to exactly `m` factors; neither side changes.
  set z := (s + Multiset.replicate (m - Multiset.card s) 0).map fun x => 1 + x * t
  have hz : ∀ x ∈ z, 0 ≤ x := by
    simp only [z, Multiset.mem_map, Multiset.mem_add, Multiset.mem_replicate]
    rintro _ ⟨x, hx | ⟨-, rfl⟩, rfl⟩
    · have := hs x hx; positivity
    · norm_num
  have hcardz : Multiset.card z = m := by simp [z]; omega
  have h := Real.geom_mean_le_arith_mean z.toEnumFinset (fun _ => 1) Prod.fst
    (fun _ _ => zero_le_one) (by simp [hcardz, hm]) fun x hx =>
      hz _ (Multiset.mem_of_mem_toEnumFinset hx)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, Multiset.card_toEnumFinset, hcardz,
    nsmul_one, ← Multiset.prod_eq_prod_toEnumFinset, ← Multiset.sum_eq_sum_toEnumFinset] at h
  have hprod : z.prod = (s.map fun x => 1 + x * t).prod := by simp [z]
  have hsum : z.sum / m = 1 + s.sum * t / m := by
    simp only [z, Multiset.map_add, Multiset.map_replicate, zero_mul, add_zero, Multiset.sum_add,
      Multiset.sum_map_add, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one,
      Multiset.sum_map_mul_right, Multiset.map_id']
    field_simp
    rw [Nat.cast_sub hcard]
    ring
  rw [hprod, hsum] at h
  have hP : 0 ≤ (s.map fun x => 1 + x * t).prod := hprod ▸ Multiset.prod_nonneg hz
  calc (s.map fun x => 1 + x * t).prod
      = ((s.map fun x => 1 + x * t).prod ^ ((m : ℝ)⁻¹)) ^ m :=
        (Real.rpow_inv_natCast_pow hP hm.ne').symm
    _ ≤ (1 + s.sum * t / m) ^ m := pow_le_pow_left₀ (by positivity) h m

/-- The choice of `t` in the univariate Gurvits inequality: if `c * t ≤ a * (1 + b * t / m) ^ m`
for all `t > 0`, then `((m - 1) / m) ^ (m - 1) * c ≤ a * b`. For `m = 1`, `t = a / ε` for all
`ε > 0` gives `c ≤ a * b + ε`. For `m ≥ 2` and `c > 0`, setting
`c' = ((m - 1) / m) ^ (m - 1) * c` and evaluating at `t = m * a / ((m - 1) * c')` gives
`c * t = a * (m / (m - 1)) ^ m`, and taking `m`-th roots yields `c' ≤ a * b` without `0 < b`. -/
private theorem pow_mul_le_of_forall_mul_le {a b c : ℝ} {m : ℕ} (hm : 1 ≤ m) (ha : 0 < a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (h : ∀ t : ℝ, 0 < t → c * t ≤ a * (1 + b * t / m) ^ m) :
    (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m - 1) * c ≤ a * b := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h ⊢
  push_cast at h ⊢
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [CharP.cast_eq_zero, zero_div, pow_zero, one_mul]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := h (a / ε) (by positivity)
    simp only [CharP.cast_eq_zero, zero_add, div_one, pow_one] at this
    field_simp at this
    nlinarith
  rcases hc.eq_or_lt with rfl | hc
  · simp only [mul_zero]; positivity
  set c' := ((k : ℝ) / (k + 1)) ^ k * c
  have hc' : 0 < c' := by positivity
  have h1 := h ((k + 1) * a / (k * c')) (by positivity)
  have hlhs : c * ((k + 1) * a / (k * c')) = a * ((k + 1) / k) ^ (k + 1) := by
    simp only [c', div_pow]; field_simp; ring
  have h2 : ((k : ℝ) + 1) / k ≤ 1 + b * ((k + 1) * a / (k * c')) / (k + 1) :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega)).1
      (le_of_mul_le_mul_left (hlhs ▸ h1) ha)
  field_simp at h2
  linarith

/-- Univariate Gurvits inequality: if `g : Polynomial ℝ` splits with all roots `≤ 0`, has
nonnegative coefficients, degree at most `m ≥ 1`, and satisfies `c * t ≤ g(t)` for all `t > 0`
(with `0 ≤ c`), then `((m - 1) / m) ^ (m - 1) * c ≤ g.coeff 1`. -/
private theorem univariate_gurvits {g : Polynomial ℝ} {m : ℕ} {c : ℝ}
    (hm : 1 ≤ m) (hg0 : g ≠ 0) (hgnn : ∀ k, 0 ≤ g.coeff k) (hdeg : g.natDegree ≤ m)
    (hsplits : g.Splits) (hroots : ∀ r ∈ g.roots, r ≤ 0)
    (hc0 : 0 ≤ c) (hbound : ∀ t : ℝ, 0 < t → c * t ≤ g.eval t) :
    (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m - 1) * c ≤ g.coeff 1 := by
  by_cases ha0 : g.coeff 0 = 0
  · -- `g = X * g.divX`, so `c ≤ g.divX t` for `t > 0`, and `t → 0⁺` gives `c ≤ g.coeff 1`.
    have hle : ∀ t : ℝ, 0 < t → c ≤ g.divX.eval t := fun t ht => by
      have hb := hbound t ht
      rw [← Polynomial.X_mul_divX_add g, ha0, Polynomial.C_0, add_zero, Polynomial.eval_mul,
        Polynomial.eval_X, mul_comm c] at hb
      exact le_of_mul_le_mul_left hb ht
    have hc_le : c ≤ g.coeff 1 := by
      rw [← Polynomial.coeff_divX, Polynomial.coeff_zero_eq_eval_zero]
      exact ge_of_tendsto (g.divX.continuous.continuousWithinAt (s := Set.Ioi 0)).tendsto
        (eventually_nhdsWithin_of_forall hle)
    have hfac : (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m - 1) ≤ 1 :=
      pow_le_one₀ (by positivity) (div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le m 1)
        (by positivity))
    exact (mul_le_of_le_one_left hc0 hfac).trans hc_le
  -- Otherwise `0` is not a root, and `g t = g 0 * ∏_r (1 + t / (-r))` over the roots `r < 0`.
  have heval0 : g.eval 0 ≠ 0 := by rwa [← Polynomial.coeff_zero_eq_eval_zero]
  have hr0 : ∀ r ∈ g.roots, r ≠ 0 := fun r hr h0 =>
    heval0 (by simpa [h0] using (Polynomial.mem_roots hg0).1 hr)
  set B := g.roots.map fun r => (-r)⁻¹ with hBdef
  have hB : ∀ x ∈ B, 0 ≤ x := by
    simp only [B, Multiset.mem_map]
    rintro _ ⟨r, hr, rfl⟩
    exact inv_nonneg.2 (neg_nonneg.2 (hroots r hr))
  have hfac : ∀ t, g.eval t = g.coeff 0 * (B.map fun x => 1 + x * t).prod := fun t => by
    rw [Polynomial.coeff_zero_eq_eval_zero, hsplits.eval_eq_prod_roots,
      hsplits.eval_eq_prod_roots, mul_assoc, hBdef, Multiset.map_map, ← Multiset.prod_map_mul]
    refine congrArg _ (congrArg _ (Multiset.map_congr rfl fun r hr => ?_))
    have := hr0 r hr
    simp only [Function.comp_apply]
    field_simp
    ring
  -- The logarithmic derivative at `0` gives `∑_r 1 / (-r) = g.coeff 1 / g.coeff 0`.
  have hsum : g.coeff 1 = g.coeff 0 * B.sum := by
    have hder := hsplits.eval_derivative_div_eval_of_ne_zero heval0
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative] at hder
    simp only [zero_add, Nat.cast_zero, zero_sub, one_div] at hder
    rw [← hder, Polynomial.coeff_zero_eq_eval_zero]
    field_simp
  rw [hsum]
  refine pow_mul_le_of_forall_mul_le hm (lt_of_le_of_ne (hgnn 0) (Ne.symm ha0))
    (Multiset.sum_nonneg hB) hc0 fun t ht => (hbound t ht).trans ?_
  rw [hfac]
  exact mul_le_mul_of_nonneg_left (prod_one_add_mul_le_pow hB ht.le (by omega)
    ((Multiset.card_map _ _).trans_le ((Polynomial.card_roots' g).trans hdeg))) (hgnn 0)

/-! ### Gurvits's theorem for homogeneous real-stable polynomials -/

/-- One-step degree-refined capacity reduction [Gurvits2008]: for a real-stable polynomial `p` in
`n + 1` variables with nonnegative coefficients and `X 0`-degree at most `D ≥ 1`, differentiating in
`X 0` and setting `X 0 = 0` multiplies the capacity by at least `((D - 1) / D) ^ (D - 1)`. -/
theorem capacity_step_of_degree_le {n D : ℕ} {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hs : IsRealStable p) (hnn : ∀ m, 0 ≤ p.coeff m) (hD1 : 1 ≤ D)
    (hD : ∀ d, p.coeff d ≠ 0 → d 0 ≤ D) :
    (((D - 1 : ℕ) : ℝ) / (D : ℝ)) ^ (D - 1) * p.capacity ≤
      ((finSuccEquiv ℝ n p).coeff 1).capacity := by
  by_cases hp0 : p = 0
  · subst hp0
    simp [capacity_zero]
  refine le_capacity_of_forall fun x hx => ?_
  set g : Polynomial ℝ := Polynomial.map (MvPolynomial.eval x) (finSuccEquiv ℝ n p)
  obtain ⟨hg0, hsplits, hroots⟩ := slice_splits_nonpos_roots hs hnn hp0 hx
  have hgnn : ∀ k, 0 ≤ g.coeff k := fun k => by
    rw [Polynomial.coeff_map]
    exact eval_nonneg_of_coeff_nonneg (fun m => by rw [finSuccEquiv_coeff_coeff]; exact hnn _)
      fun j => (hx j).le
  have hdeg : g.natDegree ≤ D := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => ?_
    rw [Polynomial.coeff_map]
    have hk0 : (finSuccEquiv ℝ n p).coeff k = 0 := by
      ext m
      rw [AddMonoidAlgebra.coeff_zero, finSuccEquiv_coeff_coeff]
      by_contra hne
      have := hD (m.cons k) hne
      simp only [Finsupp.cons_zero] at this
      omega
    rw [hk0, map_zero]
  have hbound : ∀ t : ℝ, 0 < t → (p.capacity * ∏ j, x j) * t ≤ g.eval t := by
    intro t ht
    have hcap := capacity_le_div_prod hnn (x := Fin.cons t x) fun i => by
      refine Fin.cases ?_ ?_ i
      · exact ht
      · exact hx
    rw [eval_eq_eval_mv_eval', Fin.prod_univ_succ, Fin.cons_zero] at hcap
    simp only [Fin.cons_succ] at hcap
    have hprod_pos : 0 < t * ∏ j, x j := mul_pos ht (Finset.prod_pos fun j _ => hx j)
    have := (le_div_iff₀ hprod_pos).1 hcap
    linarith
  have hgurv := univariate_gurvits (m := D) (c := p.capacity * ∏ j, x j)
    hD1 hg0 hgnn hdeg hsplits hroots
    (mul_nonneg (capacity_nonneg hnn) (Finset.prod_nonneg fun j _ => (hx j).le)) hbound
  have hcoeff1 : g.coeff 1 = MvPolynomial.eval x ((finSuccEquiv ℝ n p).coeff 1) := by
    simp [g, Polynomial.coeff_map]
  rw [hcoeff1] at hgurv
  simpa only [mul_assoc] using hgurv

/-- One-step capacity reduction: for a homogeneous degree-`(n + 1)` real-stable polynomial `p` in
`n + 1` variables with nonnegative coefficients, differentiating in `X 0` and setting `X 0 = 0`
multiplies the capacity by at least `(n / (n + 1)) ^ n`. -/
private theorem capacity_step {n : ℕ} {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hs : IsRealStable p) (hnn : ∀ m, 0 ≤ p.coeff m) (hhom : p.IsHomogeneous (n + 1)) :
    ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ n * p.capacity ≤
      ((finSuccEquiv ℝ n p).coeff 1).capacity := by
  simpa only [Nat.add_sub_cancel] using
    capacity_step_of_degree_le (D := n + 1) hs hnn (Nat.succ_pos n) fun d hd => by
      have hdeg := hhom hd
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hdeg
      calc d 0 ≤ ∑ i : Fin (n + 1), d i :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
        _ = n + 1 := by simpa using hdeg

/-- **Gurvits's capacity lower bound** [Gurvits2008], [LaurentSchrijver2010]: for any homogeneous
degree-`n` real-stable polynomial `p` in `n` variables with nonnegative coefficients,

`(n! / n ^ n) * p.capacity ≤ p.coeff (1, …, 1)`. -/
theorem factorial_div_pow_mul_capacity_le_coeff :
    ∀ {n : ℕ} {p : MvPolynomial (Fin n) ℝ},
      IsRealStable p → (∀ m, 0 ≤ p.coeff m) → p.IsHomogeneous n →
      ((n.factorial : ℝ) / (n : ℝ) ^ n) * p.capacity ≤
        p.coeff (Finsupp.equivFunOnFinite.symm fun _ => 1)
  | 0, p, _, hnn, _ => by
    have hcap : p.capacity ≤ p.coeff 0 := by
      have h := capacity_le_div_prod hnn (x := Fin.elim0) (fun i => i.elim0)
      have hev : MvPolynomial.eval Fin.elim0 p = p.coeff 0 := by
        rw [eval_eq]
        have hsub : ∀ m : Fin 0 →₀ ℕ, m = 0 := fun m => by ext i; exact i.elim0
        by_cases h0 : p.coeff 0 = 0
        · have : p.support = ∅ := by
            ext m; simp [hsub m, h0]
          simp [this, h0]
        · have : p.support = {0} := by
            ext m; simp [hsub m, h0]
          simp [this]
      simpa [hev] using h
    have h0eq : (Finsupp.equivFunOnFinite.symm fun _ : Fin 0 => 1) = 0 := by
      ext i; exact i.elim0
    simpa [h0eq] using hcap
  | n + 1, p, hs, hnn, hhom => by
    set q : MvPolynomial (Fin n) ℝ := (finSuccEquiv ℝ n p).coeff 1
    have hq_rs : IsRealStable q := isRealStable_coeff_one_finSuccEquiv hs hnn
    have hq_nn : ∀ m, 0 ≤ q.coeff m := fun m => by
      rw [finSuccEquiv_coeff_coeff]; exact hnn _
    have hq_hom : q.IsHomogeneous n := by
      intro m hm
      rw [finSuccEquiv_coeff_coeff] at hm
      have hdeg := hhom hm
      have hcons_deg : Finsupp.weight 1 (m.cons 1) = Finsupp.weight 1 m + 1 := by
        have h1 : ∀ {k : ℕ} (d : Fin k →₀ ℕ), Finsupp.weight 1 d = ∑ i : Fin k, d i := by
          intro k d
          simp [Finsupp.weight_apply, Finsupp.sum_fintype]
        rw [h1, h1, Fin.sum_univ_succ, Finsupp.cons_zero]
        simp only [Finsupp.cons_succ]
        omega
      omega
    have hih := factorial_div_pow_mul_capacity_le_coeff hq_rs hq_nn hq_hom
    have hstep := capacity_step hs hnn hhom
    have hfac : ((n.factorial : ℝ) / (n : ℝ) ^ n) * ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ n =
        (((n + 1).factorial : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (n + 1)) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · norm_num
      · have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn_pos.ne'
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [Nat.factorial_succ, pow_succ, div_pow, Nat.cast_mul]
        field_simp
    have hcoeff_eq : q.coeff (Finsupp.equivFunOnFinite.symm fun _ => 1) =
        p.coeff (Finsupp.equivFunOnFinite.symm fun _ => 1) := by
      rw [finSuccEquiv_coeff_coeff]
      congr 1
      ext i
      refine Fin.cases ?_ ?_ i
      · simp
      · intro j; simp
    rw [← hcoeff_eq, ← hfac, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hstep (by positivity)).trans hih

end MvPolynomial

namespace Matrix

/-- The product of linear forms associated with a square matrix `A : Matrix (Fin n) (Fin n) ℝ`. -/
@[expose]
noncomputable def rowLinearProd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∏ i : Fin n, ∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X j

/-- Every coefficient of `rowLinearProd A` is nonnegative when `A` is entrywise nonnegative. -/
theorem rowLinearProd_coeff_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : ∀ m, 0 ≤ (rowLinearProd A).coeff m := by
  have hmul : ∀ {p q : MvPolynomial (Fin n) ℝ},
      (∀ m, 0 ≤ p.coeff m) → (∀ m, 0 ≤ q.coeff m) → ∀ m, 0 ≤ (p * q).coeff m := by
    intro p q hp hq m
    rw [MvPolynomial.coeff_mul]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x.1) (hq x.2)
  have hprod : ∀ (s : Finset (Fin n)) (f : Fin n → MvPolynomial (Fin n) ℝ),
      (∀ i ∈ s, ∀ m, 0 ≤ (f i).coeff m) → ∀ m, 0 ≤ (∏ i ∈ s, f i).coeff m := by
    classical
    intro s f hf
    induction s using Finset.induction_on with
    | empty =>
      intro m
      rw [Finset.prod_empty, MvPolynomial.coeff_one]
      split_ifs <;> norm_num
    | insert a s ha ih =>
      intro m
      rw [Finset.prod_insert ha]
      exact hmul (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)) m
  refine hprod Finset.univ _ fun i _ m => ?_
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  split_ifs
  · exact mul_nonneg (hA i j) zero_le_one
  · rw [mul_zero]

/-- `rowLinearProd A` is homogeneous of degree `n`. -/
theorem rowLinearProd_isHomogeneous {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (rowLinearProd A).IsHomogeneous n := by
  have hlin : ∀ i : Fin n,
      (∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X j).IsHomogeneous 1 := by
    intro i
    refine MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 fun j _ => ?_
    have hC : (MvPolynomial.C (A i j) : MvPolynomial (Fin n) ℝ).IsHomogeneous 0 :=
      MvPolynomial.isHomogeneous_C _ _
    have hX : (MvPolynomial.X j : MvPolynomial (Fin n) ℝ).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X _ _
    simpa using hC.mul hX
  have hprod := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun i : Fin n => ∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X j)
    (fun _ => 1) (fun i _ => hlin i)
  simpa [rowLinearProd, Finset.sum_const, Finset.card_fin] using hprod

/-- The multilinear coefficient of `rowLinearProd A` equals `A.permanent`. -/
theorem rowLinearProd_coeff_ones {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (rowLinearProd A).coeff (Finsupp.equivFunOnFinite.symm fun _ => 1) = A.permanent := by
  classical
  have hexp : rowLinearProd A =
      ∑ f : Fin n → Fin n,
        MvPolynomial.monomial (∑ i : Fin n, Finsupp.single (f i) 1) (∏ i : Fin n, A i (f i)) := by
    rw [rowLinearProd, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_mul_distrib, ← map_prod, MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _
      (fun _ => pow_zero _)]
    congr 1
    have hprod_X : ∏ i : Fin n, (MvPolynomial.X (f i) : MvPolynomial (Fin n) ℝ) =
        ∏ j : Fin n, (MvPolynomial.X j : MvPolynomial (Fin n) ℝ) ^
          ((∑ i : Fin n, Finsupp.single (f i) 1) j) := by
      have hcard : ∀ j : Fin n, (∑ i : Fin n, Finsupp.single (f i) 1) j =
          (Finset.univ.filter fun i : Fin n => f i = j).card := by
        intro j
        rw [sum_apply, Finset.card_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Finsupp.single_apply, eq_comm (a := j)]
      simp_rw [hcard]
      rw [← Finset.prod_fiberwise Finset.univ f
        (fun i => (MvPolynomial.X (f i) : MvPolynomial (Fin n) ℝ))]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Finset.prod_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]]
      rw [Finset.prod_const]
    exact hprod_X
  rw [hexp, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  have hbij_iff : ∀ f : Fin n → Fin n,
      (∑ i : Fin n, Finsupp.single (f i) 1) = (Finsupp.equivFunOnFinite.symm fun _ => 1) ↔
        Function.Bijective f := by
    intro f
    rw [Finsupp.ext_iff]
    constructor
    · intro h
      have hsurj : Function.Surjective f := by
        intro j
        have hj := h j
        rw [sum_apply, Finsupp.coe_equivFunOnFinite_symm] at hj
        have hcard : (Finset.univ.filter fun i : Fin n => f i = j).card = 1 := by
          rw [Finset.card_filter]
          simpa only [Finsupp.single_apply, eq_comm (a := j)] using hj
        obtain ⟨i, hi⟩ := Finset.card_pos.1 (hcard.symm ▸ Nat.zero_lt_one)
        exact ⟨i, (Finset.mem_filter.1 hi).2⟩
      exact Finite.injective_iff_bijective.1 (Finite.surjective_iff_bijective.1 hsurj).1
    · intro h j
      rw [sum_apply, Finsupp.coe_equivFunOnFinite_symm]
      obtain ⟨i₀, hi₀⟩ := h.2 j
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀]
      · intro i _ hne
        have : f i ≠ j := fun hfi => hne (h.1 (hfi.trans hi₀.symm))
        simp [this.symm]
      · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
  rw [← Finset.sum_filter, ← permanent_transpose, permanent]
  refine Finset.sum_nbij'
    (fun f => if hf : Function.Bijective f then Equiv.ofBijective f hf else 1)
    (fun σ => (σ : Fin n → Fin n)) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro σ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ((hbij_iff σ).2 σ.bijective).symm
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hbf := (hbij_iff f).1 hf.symm
    rw [dite_eq_left hbf]
    rfl
  · intro σ _
    ext i
    rw [dite_eq_left σ.bijective]
    rfl
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hbf := (hbij_iff f).1 hf.symm
    rw [dite_eq_left hbf]
    rfl

private theorem rowLinearProd_isRealStable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin n)) : IsRealStable (rowLinearProd A) := by
  refine Or.inr fun z hz => ?_
  rw [rowLinearProd, map_prod]
  refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
  rw [map_sum]
  have him_pos : 0 < (∑ j : Fin n, (A i j : ℂ) * z j).im := by
    rw [Complex.im_sum]
    have hsum1 : ∑ j : Fin n, A i j = 1 := sum_row_of_mem_doublyStochastic hA i
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, 0 < A i j₀ := by
      by_contra hall
      push Not at hall
      have h0 : ∑ j : Fin n, A i j = 0 :=
        Finset.sum_eq_zero fun j _ => le_antisymm (hall j) (nonneg_of_mem_doublyStochastic hA)
      linarith
    refine Finset.sum_pos' (fun j _ => ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_nonneg (nonneg_of_mem_doublyStochastic hA) (hz j).le
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_pos hj₀ (hz j₀)
  intro hzero
  have hrew : ∑ j : Fin n, MvPolynomial.aeval z (MvPolynomial.C (A i j) * MvPolynomial.X j) =
      ∑ j : Fin n, (A i j : ℂ) * z j :=
    Finset.sum_congr rfl fun j _ => by simp
  rw [hrew] at hzero
  rw [hzero, Complex.zero_im] at him_pos
  exact lt_irrefl 0 him_pos

/-- Weighted AM-GM lower bound: `1 ≤ (rowLinearProd A).capacity` for doubly stochastic `A`. -/
theorem one_le_capacity_rowLinearProd {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin n)) : 1 ≤ (rowLinearProd A).capacity := by
  refine MvPolynomial.le_capacity_of_forall fun x hx => ?_
  rw [one_mul, rowLinearProd, map_prod]
  have hrow_amgm : ∀ i : Fin n,
      ∏ j : Fin n, (x j) ^ (A i j) ≤
        MvPolynomial.eval x (∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X j) := by
    intro i
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    exact Real.geom_mean_le_arith_mean_weighted Finset.univ (fun j => A i j) x
      (fun j _ => nonneg_of_mem_doublyStochastic hA)
      (sum_row_of_mem_doublyStochastic hA i) (fun j _ => (hx j).le)
  calc ∏ j : Fin n, x j
      = ∏ j : Fin n, (x j) ^ (∑ i : Fin n, A i j) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [sum_col_of_mem_doublyStochastic hA j, Real.rpow_one]
    _ = ∏ j : Fin n, ∏ i : Fin n, (x j) ^ (A i j) := by
        refine Finset.prod_congr rfl fun j _ => Real.rpow_sum_of_pos (hx j) _ _
    _ = ∏ i : Fin n, ∏ j : Fin n, (x j) ^ (A i j) := Finset.prod_comm
    _ ≤ ∏ i : Fin n, MvPolynomial.eval x
          (∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X j) :=
        Finset.prod_le_prod₀
          (fun i _ => Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hx j).le _)
          (fun i _ => hrow_amgm i)

/-- **Van der Waerden's conjecture** (Egorychev–Falikman theorem, proved via Gurvits's capacity
method) [Egorychev1981], [Falikman1981], [Gurvits2008], [LaurentSchrijver2010]: the permanent of
every `n × n` doubly stochastic real matrix is at least `n! / n ^ n`. -/
theorem factorial_div_pow_le_permanent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A ∈ doublyStochastic ℝ ι) :
    ((Fintype.card ι).factorial : ℝ) / (Fintype.card ι : ℝ) ^ Fintype.card ι ≤ A.permanent := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let B : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ := A.reindex e e
  have hB : B ∈ doublyStochastic ℝ (Fin (Fintype.card ι)) := reindex_mem_doublyStochastic hA
  have hperm : B.permanent = A.permanent :=
    Cslib.ForMathlib.Matrix.permanent_submatrix_equiv e.symm A
  rw [← hperm, ← rowLinearProd_coeff_ones B]
  have hgurv := MvPolynomial.factorial_div_pow_mul_capacity_le_coeff
    (rowLinearProd_isRealStable hB)
    (rowLinearProd_coeff_nonneg fun _ _ => nonneg_of_mem_doublyStochastic hB)
    (rowLinearProd_isHomogeneous B)
  have hcap := one_le_capacity_rowLinearProd hB
  calc ((Fintype.card ι).factorial : ℝ) / (Fintype.card ι : ℝ) ^ Fintype.card ι
      = (((Fintype.card ι).factorial : ℝ) / (Fintype.card ι : ℝ) ^ Fintype.card ι) * 1 :=
        (mul_one _).symm
    _ ≤ (((Fintype.card ι).factorial : ℝ) / (Fintype.card ι : ℝ) ^ Fintype.card ι) *
          (rowLinearProd B).capacity :=
        mul_le_mul_of_nonneg_left hcap (by positivity)
    _ ≤ (rowLinearProd B).coeff (Finsupp.equivFunOnFinite.symm fun _ => 1) := hgurv

/-- **Equality in van der Waerden's bound**: the uniform matrix `A i j = (card ι)⁻¹` has permanent
`(card ι)! / (card ι) ^ (card ι)`. -/
theorem permanent_uniform_eq_factorial_div_pow (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (Matrix.of fun _ _ : ι => ((Fintype.card ι : ℝ)⁻¹)).permanent =
      ((Fintype.card ι).factorial : ℝ) / (Fintype.card ι : ℝ) ^ Fintype.card ι := by
  simp only [permanent, of_apply, Finset.prod_const, Finset.card_univ, Finset.sum_const,
    Fintype.card_perm, nsmul_eq_mul, inv_pow, div_eq_mul_inv]

end Matrix
