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
import Mathlib.Data.Multiset.Fintype
import Mathlib.Tactic.ComputeDegree -- shake: keep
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
  obtain ⟨m₀, hm₀⟩ := Finset.ne_empty_iff_nonempty.1 (show p.support ≠ ∅ by simp [hp0])
  rw [eval_eq]
  exact Finset.sum_pos' (fun m _ => mul_nonneg (hp m)
      (Finset.prod_nonneg fun i _ => pow_nonneg (hx i).le _))
    ⟨m₀, hm₀, mul_pos (lt_of_le_of_ne (hp m₀) (Ne.symm (MvPolynomial.mem_support_iff.1 hm₀)))
      (Finset.prod_pos fun i _ => pow_pos (hx i) _)⟩

private theorem capacity_set_nonempty {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℝ) :
    {y : ℝ | ∃ x : σ → ℝ, (∀ i, 0 < x i) ∧ y = MvPolynomial.eval x p / ∏ i, x i}.Nonempty :=
  ⟨MvPolynomial.eval (fun _ => 1) p / ∏ _ : σ, (1 : ℝ), fun _ => 1, fun _ => one_pos, rfl⟩

private theorem capacity_set_bddBelow {σ : Type*} [Fintype σ] {p : MvPolynomial σ ℝ}
    (hp : ∀ m, 0 ≤ p.coeff m) :
    BddBelow {y : ℝ | ∃ x : σ → ℝ, (∀ i, 0 < x i) ∧ y = MvPolynomial.eval x p / ∏ i, x i} :=
  ⟨0, by
    rintro _ ⟨x, hx, rfl⟩
    exact div_nonneg (eval_nonneg_of_coeff_nonneg hp fun i => (hx i).le)
      (Finset.prod_nonneg fun i _ => (hx i).le)⟩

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
    c ≤ p.capacity :=
  le_csInf (capacity_set_nonempty p) <| by
    rintro _ ⟨x, hx, rfl⟩
    exact (le_div_iff₀ (Finset.prod_pos fun i _ => hx i)).2 (h x hx)

/-- Capacity of a polynomial with nonnegative coefficients is nonnegative. -/
theorem capacity_nonneg {σ : Type*} [Fintype σ] {p : MvPolynomial σ ℝ}
    (hp : ∀ m, 0 ≤ p.coeff m) : 0 ≤ p.capacity :=
  le_capacity_of_forall fun x hx => by
    rw [zero_mul]
    exact eval_nonneg_of_coeff_nonneg hp fun i => (hx i).le

private theorem capacity_zero {σ : Type*} [Fintype σ] : (0 : MvPolynomial σ ℝ).capacity = 0 :=
  le_antisymm
    (by
      simpa using capacity_le_div_prod (p := (0 : MvPolynomial σ ℝ)) (fun _ => le_rfl)
        (x := fun _ => 1) fun _ => one_pos)
    (capacity_nonneg fun _ => le_rfl)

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
  conv_lhs => rw [q.as_sum, rayPoly, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans ((Finset.fold_max_le q.totalDegree).2
    ⟨Nat.zero_le _, fun m hm => ?_⟩)
  dsimp only [Function.comp_apply]
  rw [MvPolynomial.aeval_monomial, Finsupp.prod]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  exact (Finset.sum_le_sum fun j _ => by compute_degree!).trans
    (Finset.le_sup (f := fun d : Fin n →₀ ℕ => d.sum fun _ e => e) hm)

private theorem rayPoly_ne_zero {n : ℕ} {q : MvPolynomial (Fin n) ℝ}
    (hq : ∀ m, 0 ≤ q.coeff m) (hq0 : q ≠ 0) {w : Fin n → ℂ} (hw : ∀ j, 0 < (w j).im) :
    rayPoly q w ≠ 0 := by
  let s : ℝ := (∑ j : Fin n, |(w j).re| / (w j).im) + 1
  have hx : ∀ j : Fin n, 0 < (w j).re + (w j).im * s := fun j => by
    have hdiv : |(w j).re| / (w j).im < s := lt_add_of_le_of_pos
      (Finset.single_le_sum (f := fun i : Fin n => |(w i).re| / (w i).im)
        (fun i _ => div_nonneg (abs_nonneg _) (hw i).le) (Finset.mem_univ j))
      one_pos
    linarith [(div_lt_iff₀ (hw j)).1 hdiv, neg_abs_le (w j).re]
  intro hzero
  have hev := eval_rayPoly q w (s : ℂ)
  rw [hzero, Polynomial.eval_zero, MvPolynomial.aeval_def,
    show (fun j : Fin n => ((w j).re : ℂ) + ((w j).im : ℂ) * (s : ℂ)) =
      algebraMap ℝ ℂ ∘ fun j => (w j).re + (w j).im * s from funext fun j => by
        simp only [Function.comp_apply, Complex.coe_algebraMap]
        norm_cast,
    ← MvPolynomial.eval₂_comp (algebraMap ℝ ℂ)] at hev
  exact (eval_pos_of_coeff_nonneg hq hq0 hx).ne' (Complex.ofReal_eq_zero.1 hev.symm)

private theorem eval_rayPoly_I {n : ℕ} (q : MvPolynomial (Fin n) ℝ) (w : Fin n → ℂ) :
    (rayPoly q w).eval Complex.I = MvPolynomial.aeval w q := by
  rw [eval_rayPoly, show (fun j : Fin n => ((w j).re : ℂ) + ((w j).im : ℂ) * Complex.I) = w from
    funext fun j => Complex.re_add_im (w j)]

private theorem continuous_coeff_rayPoly {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    ∀ m : ℕ, Continuous (fun u : Fin n → ℂ => (rayPoly p u).coeff m) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact fun _ => by simp [rayPoly, continuous_const]
  | add _ _ hp hq =>
    intro m
    simpa only [rayPoly, map_add, Polynomial.coeff_add] using (hp m).fun_add (hq m)
  | mul_X _ j hp =>
    rintro (_ | m)
    · simpa only [rayPoly, map_mul, aeval_X, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
        ← mul_assoc, Polynomial.coeff_mul_X_zero, add_zero] using (hp 0).fun_mul (by fun_prop)
    · simpa only [rayPoly, map_mul, aeval_X, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
        ← mul_assoc, Polynomial.coeff_mul_X] using
        ((hp (m + 1)).fun_mul (by fun_prop)).fun_add ((hp m).fun_mul (by fun_prop))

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
  let u : ℝ → Fin (n + 1) → ℂ := fun ε => Fin.cons ((ε : ℂ) * Complex.I) w
  have hu0 : ∀ r : MvPolynomial (Fin (n + 1)) ℝ,
      rayPoly r (u 0) = rayPoly ((finSuccEquiv ℝ n r).coeff 0) w := fun r => by
    induction r using MvPolynomial.induction_on with
    | C a => simp [rayPoly, finSuccEquiv_apply]
    | add r₁ r₂ h₁ h₂ =>
      simp only [rayPoly, map_add, Polynomial.coeff_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
    | mul_X r₁ i h₁ =>
      cases i using Fin.cases with
      | zero => simp [rayPoly, u, finSuccEquiv_X_zero]
      | succ j =>
        simp only [rayPoly, map_mul, aeval_X, finSuccEquiv_X_succ, Polynomial.coeff_mul_C] at h₁ ⊢
        rw [h₁]
        simp [u]
  have hu_cont : Continuous u := continuous_pi <| Fin.cases (by fun_prop) fun _ => continuous_const
  have hne := Cslib.RealStable.polynomial_hurwitz_upperHalf
    (rayPoly_ne_zero (fun m => (finSuccEquiv_coeff_coeff m p 0).symm ▸ hnn _) hq0 hw)
    (Filter.Eventually.of_forall fun ε => rayPoly_natDegree_le p (u ε))
    (fun m => by
      simpa only [Function.comp_def, hu0 p] using
        (((continuous_coeff_rayPoly p m).comp hu_cont).tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) fun ε (hε : 0 < ε) s hs_im => by
      rw [eval_rayPoly]
      refine hs _ (Fin.forall_iff_succ.2 ⟨by simp [u, hε, hs_im], fun j => ?_⟩)
      simpa [u] using mul_pos (hw j) hs_im)
    Complex.I (by simp)
  rwa [eval_rayPoly_I] at hne

/-- The partial derivative `pderiv 0 p` preserves real stability for polynomials with nonnegative
coefficients. -/
private theorem isRealStable_pderiv_zero {n : ℕ} {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hs : IsRealStable p) (hnn : ∀ m, 0 ≤ p.coeff m) :
    IsRealStable (pderiv 0 p) := by
  set q := pderiv 0 p
  by_cases hq0 : q = 0
  · exact Or.inl hq0
  have hq_nn : ∀ m, 0 ≤ q.coeff m := fun m => by
    rw [coeff_pderiv]
    exact mul_nonneg (hnn _) (by positivity)
  refine Or.inr fun w hw => ?_
  let P : ℝ → Polynomial ℂ := fun ε => Polynomial.C (ε : ℂ) * rayPoly p w + rayPoly q w
  have hP_no : ∀ ε > 0, ∀ s : ℂ, 0 < s.im → (P ε).eval s ≠ 0 := by
    intro ε hε s hs_im
    have hst := Cslib.RealStable.isRealStable_add_mul_pderiv hs 0 ε⁻¹
    have hne0 : p + C ε⁻¹ * q ≠ 0 := fun h0 => by
      have hev := congrArg (MvPolynomial.eval (fun _ => (1 : ℝ))) h0
      simp only [map_add, map_mul, eval_C, map_zero] at hev
      have hp_nn := eval_nonneg_of_coeff_nonneg hnn (fun _ => zero_le_one)
      have hq_pos := eval_pos_of_coeff_nonneg hq_nn hq0 (fun _ => one_pos)
      nlinarith [inv_pos.2 hε]
    have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
    have hev : (P ε).eval s = (ε : ℂ) *
        MvPolynomial.aeval (fun j => ((w j).re : ℂ) + ((w j).im : ℂ) * s) (p + C ε⁻¹ * q) := by
      simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, eval_rayPoly,
        map_add, map_mul, aeval_C, Complex.coe_algebraMap, Complex.ofReal_inv, mul_add]
      rw [← mul_assoc, mul_inv_cancel₀ hεc, one_mul]
    rw [hev]
    refine mul_ne_zero hεc ((hst.resolve_left hne0) _ fun j => ?_)
    simpa using mul_pos (hw j) hs_im
  have hP_lim (m : ℕ) :
      Tendsto (fun ε => (P ε).coeff m) (𝓝[>] 0) (𝓝 ((rayPoly q w).coeff m)) := by
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    have hof : Tendsto Complex.ofReal (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using (hof.mul_const _).add tendsto_const_nhds
  have hne := Cslib.RealStable.polynomial_hurwitz_upperHalf
    (rayPoly_ne_zero hq_nn hq0 hw)
    (Filter.Eventually.of_forall fun _ => (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (le_max_left _ _)) (le_max_right _ _)))
    hP_lim (eventually_nhdsWithin_of_forall hP_no) Complex.I (by simp)
  rwa [eval_rayPoly_I] at hne

/-- The operator `p ↦ (finSuccEquiv ℝ n p).coeff 1` (i.e. `(∂p / ∂X_0)|_{X_0 = 0}`) preserves real
stability for polynomials with nonnegative coefficients. -/
theorem isRealStable_coeff_one_finSuccEquiv {n : ℕ} {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hs : IsRealStable p) (hnn : ∀ m, 0 ≤ p.coeff m) :
    IsRealStable ((finSuccEquiv ℝ n p).coeff 1) := by
  have heq : (finSuccEquiv ℝ n p).coeff 1 = (finSuccEquiv ℝ n (pderiv 0 p)).coeff 0 := by
    ext m
    rw [finSuccEquiv_coeff_coeff, finSuccEquiv_coeff_coeff, coeff_pderiv,
      show m.cons 1 = m.cons 0 + Finsupp.single 0 1 from Finsupp.ext <|
        Fin.cases (by simp) fun j => by simp]
    simp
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
  have hg_nn (k : ℕ) : 0 ≤ g.coeff k := by
    rw [Polynomial.coeff_map]
    exact eval_nonneg_of_coeff_nonneg (fun m => (finSuccEquiv_coeff_coeff m p k).symm ▸ hnn _)
      fun j => (hx j).le
  have hg_ne : g ≠ 0 := fun h0 => by
    have hpos := eval_pos_of_coeff_nonneg hnn hp0 (x := Fin.cons 1 x) (Fin.cases one_pos hx)
    rw [eval_eq_eval_mv_eval'] at hpos
    change 0 < g.eval 1 at hpos
    rw [h0, Polynomial.eval_zero] at hpos
    exact lt_irrefl 0 hpos
  have hg_eq : g = Cslib.RealStable.mvLine p 0 (Fin.cons 0 x) :=
    Polynomial.funext fun t => by
      rw [← eval_eq_eval_mv_eval' x t p, Cslib.RealStable.eval_mvLine]
      exact congrArg (MvPolynomial.eval · p) (funext fun i => by cases i using Fin.cases <;> simp)
  refine ⟨hg_ne, hg_eq ▸ Cslib.RealStable.splits_of_upperHalf_ne_zero
    (Cslib.RealStable.mvLine_upperHalf_ne_zero hs 0 (Fin.cons 0 x) (hg_eq ▸ hg_ne)), fun r hr => ?_⟩
  by_contra! hpos
  obtain ⟨k₀, hk₀⟩ := Finset.ne_empty_iff_nonempty.1 (show g.support ≠ ∅ by simp [hg_ne])
  have hev_pos : 0 < g.eval r := by
    rw [Polynomial.eval_eq_sum]
    exact Finset.sum_pos' (fun k _ => mul_nonneg (hg_nn k) (pow_nonneg hpos.le k))
      ⟨k₀, hk₀, mul_pos (lt_of_le_of_ne (hg_nn k₀) (Ne.symm (Polynomial.mem_support_iff.1 hk₀)))
        (pow_pos hpos k₀)⟩
  linarith [Polynomial.IsRoot.eq_zero ((Polynomial.mem_roots hg_ne).1 hr)]

/-- **AM-GM**, padded to `m` factors: for a multiset `s` of at most `m` nonnegative reals and
`t ≥ 0`, `∏ x ∈ s, (1 + x * t) ≤ (1 + (∑ x ∈ s, x) * t / m) ^ m`. -/
private theorem prod_one_add_mul_le_pow {s : Multiset ℝ} {m : ℕ} {t : ℝ} (hs : ∀ x ∈ s, 0 ≤ x)
    (ht : 0 ≤ t) (hm : 0 < m) (hcard : Multiset.card s ≤ m) :
    (s.map fun x => 1 + x * t).prod ≤ (1 + s.sum * t / m) ^ m := by
  set z := (s + Multiset.replicate (m - Multiset.card s) 0).map fun x => 1 + x * t
  have hz : ∀ x ∈ z, 0 ≤ x := by
    simp only [z, Multiset.mem_map, Multiset.mem_add, Multiset.mem_replicate]
    rintro _ ⟨x, hx | ⟨-, rfl⟩, rfl⟩
    · have := hs x hx
      positivity
    · norm_num
  have hcardz : Multiset.card z = m := by simp [z, hcard]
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
  exact (Real.rpow_inv_natCast_pow hP hm.ne').symm.trans_le
    (pow_le_pow_left₀ (Real.rpow_nonneg hP _) h m)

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
  · simp only [mul_zero]
    positivity
  set c' := ((k : ℝ) / (k + 1)) ^ k * c
  have hc' : 0 < c' := by positivity
  have h1 := h ((k + 1) * a / (k * c')) (by positivity)
  have hlhs : c * ((k + 1) * a / (k * c')) = a * ((k + 1) / k) ^ (k + 1) := by
    simp only [c', div_pow]
    field_simp
    ring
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
  · have hc_le : c ≤ g.coeff 1 := by
      rw [← Polynomial.coeff_divX, Polynomial.coeff_zero_eq_eval_zero]
      refine ge_of_tendsto (g.divX.continuous.continuousWithinAt (s := Set.Ioi 0)).tendsto
        (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => ?_)
      have hb := hbound t ht
      rw [← Polynomial.X_mul_divX_add g, ha0, Polynomial.C_0, add_zero, Polynomial.eval_mul,
        Polynomial.eval_X, mul_comm c] at hb
      exact le_of_mul_le_mul_left hb ht
    exact (mul_le_of_le_one_left hc0 (pow_le_one₀ (by positivity)
      (div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le m 1) (by positivity)))).trans hc_le
  have heval0 : g.eval 0 ≠ 0 := by rwa [← Polynomial.coeff_zero_eq_eval_zero]
  set B := g.roots.map fun r => (-r)⁻¹ with hBdef
  have hB : ∀ x ∈ B, 0 ≤ x := by
    simp only [B, Multiset.mem_map]
    rintro _ ⟨r, hr, rfl⟩
    exact inv_nonneg.2 (neg_nonneg.2 (hroots r hr))
  have hfac (t : ℝ) : g.eval t = g.coeff 0 * (B.map fun x => 1 + x * t).prod := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hsplits.eval_eq_prod_roots,
      hsplits.eval_eq_prod_roots, mul_assoc, hBdef, Multiset.map_map, ← Multiset.prod_map_mul]
    refine congrArg _ (congrArg _ (Multiset.map_congr rfl fun r hr => ?_))
    have hr0 : r ≠ 0 := fun h0 => heval0 (by simpa [h0] using (Polynomial.mem_roots hg0).1 hr)
    simp only [Function.comp_apply]
    field_simp
    ring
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
  have hgnn (k : ℕ) : 0 ≤ g.coeff k := by
    rw [Polynomial.coeff_map]
    exact eval_nonneg_of_coeff_nonneg (fun m => (finSuccEquiv_coeff_coeff m p k).symm ▸ hnn _)
      fun j => (hx j).le
  have hdeg : g.natDegree ≤ D := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun k hk => by
    rw [Polynomial.coeff_map, show (finSuccEquiv ℝ n p).coeff k = 0 from by
      ext m
      rw [AddMonoidAlgebra.coeff_zero, finSuccEquiv_coeff_coeff]
      by_contra hne
      have := hD (m.cons k) hne
      simp only [Finsupp.cons_zero] at this
      omega, map_zero]
  have hbound (t : ℝ) (ht : 0 < t) : (p.capacity * ∏ j, x j) * t ≤ g.eval t := by
    have hcap := capacity_le_div_prod hnn (x := Fin.cons t x) (Fin.cases ht hx)
    rw [eval_eq_eval_mv_eval', Fin.prod_univ_succ, Fin.cons_zero] at hcap
    simp only [Fin.cons_succ] at hcap
    linarith [(le_div_iff₀ (mul_pos ht (Finset.prod_pos fun j _ => hx j))).1 hcap]
  have hgurv := univariate_gurvits (m := D) (c := p.capacity * ∏ j, x j)
    hD1 hg0 hgnn hdeg hsplits hroots
    (mul_nonneg (capacity_nonneg hnn) (Finset.prod_nonneg fun j _ => (hx j).le)) hbound
  simpa only [g, Polynomial.coeff_map, mul_assoc] using hgurv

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
      exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)).trans
        (by simpa using hdeg.le)

/-- **Gurvits's capacity lower bound** [Gurvits2008], [LaurentSchrijver2010]: for any homogeneous
degree-`n` real-stable polynomial `p` in `n` variables with nonnegative coefficients,

`(n! / n ^ n) * p.capacity ≤ p.coeff (1, …, 1)`. -/
theorem factorial_div_pow_mul_capacity_le_coeff :
    ∀ {n : ℕ} {p : MvPolynomial (Fin n) ℝ},
      IsRealStable p → (∀ m, 0 ≤ p.coeff m) → p.IsHomogeneous n →
      ((n.factorial : ℝ) / (n : ℝ) ^ n) * p.capacity ≤
        p.coeff (Finsupp.equivFunOnFinite.symm fun _ => 1)
  | 0, p, _, hnn, _ => by
    have h := capacity_le_div_prod hnn (x := Fin.elim0) (fun i => i.elim0)
    have hev : MvPolynomial.eval Fin.elim0 p = p.coeff 0 := by
      rw [eval_eq', Finset.sum_subset (s₂ := {0})
        (fun m _ => Finset.mem_singleton.2 (Subsingleton.elim m 0))
        (fun _ _ hm => by simp [MvPolynomial.notMem_support_iff.1 hm])]
      simp
    simpa [hev, Subsingleton.elim (Finsupp.equivFunOnFinite.symm fun _ : Fin 0 => 1) 0] using h
  | n + 1, p, hs, hnn, hhom => by
    set q : MvPolynomial (Fin n) ℝ := (finSuccEquiv ℝ n p).coeff 1
    have hq_hom : q.IsHomogeneous n := fun m hm => by
      rw [finSuccEquiv_coeff_coeff] at hm
      have hdeg := hhom hm
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at hdeg ⊢
      simp only [Pi.one_apply, smul_eq_mul, mul_one, Fin.sum_univ_succ, Finsupp.cons_zero,
        Finsupp.cons_succ] at hdeg ⊢
      omega
    have hih := factorial_div_pow_mul_capacity_le_coeff (isRealStable_coeff_one_finSuccEquiv hs hnn)
      (fun m => (finSuccEquiv_coeff_coeff m p 1).symm ▸ hnn _) hq_hom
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
      exact congrArg p.coeff (Finsupp.ext <| Fin.cases (by simp) fun _ => by simp)
    rw [← hcoeff_eq, ← hfac, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (capacity_step hs hnn hhom) (by positivity)).trans hih

end MvPolynomial

namespace Matrix

/-- The product of linear forms associated with a square matrix `A : Matrix (Fin n) (Fin n) ℝ`. -/
@[expose]
noncomputable def rowLinearProd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∏ i : Fin n, ∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X j

/-- Every coefficient of `rowLinearProd A` is nonnegative when `A` is entrywise nonnegative. -/
theorem rowLinearProd_coeff_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : ∀ m, 0 ≤ (rowLinearProd A).coeff m :=
  Finset.prod_induction _ (fun p : MvPolynomial (Fin n) ℝ => ∀ m, 0 ≤ p.coeff m)
    (fun _ _ hp hq m => by
      rw [MvPolynomial.coeff_mul]
      exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x.1) (hq x.2))
    (fun m => by
      rw [MvPolynomial.coeff_one]
      split_ifs <;> norm_num)
    fun i _ m => by
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_nonneg fun j _ => ?_
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      split_ifs
      · exact mul_nonneg (hA i j) zero_le_one
      · rw [mul_zero]

/-- `rowLinearProd A` is homogeneous of degree `n`. -/
theorem rowLinearProd_isHomogeneous {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (rowLinearProd A).IsHomogeneous n := by
  simpa [rowLinearProd] using MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun i : Fin n => ∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X j) (fun _ => 1)
    fun i _ => MvPolynomial.IsHomogeneous.sum Finset.univ _ 1 fun j _ => by
      simpa using (MvPolynomial.isHomogeneous_C _ (A i j)).mul (MvPolynomial.isHomogeneous_X ℝ j)

/-- The multilinear coefficient of `rowLinearProd A` equals `A.permanent`. -/
theorem rowLinearProd_coeff_ones {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (rowLinearProd A).coeff (Finsupp.equivFunOnFinite.symm fun _ => 1) = A.permanent := by
  classical
  have hexp : rowLinearProd A =
      ∑ f : Fin n → Fin n,
        MvPolynomial.monomial (∑ i : Fin n, Finsupp.single (f i) 1) (∏ i : Fin n, A i (f i)) := by
    rw [rowLinearProd, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.prod_mul_distrib, ← map_prod,
      show ∏ i : Fin n, (MvPolynomial.X (f i) : MvPolynomial (Fin n) ℝ) =
        MvPolynomial.monomial (∑ i : Fin n, Finsupp.single (f i) 1) 1 from
        (MvPolynomial.monomial_sum_one Finset.univ fun i => Finsupp.single (f i) 1).symm,
      MvPolynomial.C_mul_monomial, mul_one]
  have hbij_iff (f : Fin n → Fin n) :
      (∑ i : Fin n, Finsupp.single (f i) 1) = (Finsupp.equivFunOnFinite.symm fun _ => 1) ↔
        Function.Bijective f := by
    constructor
    · intro h
      refine (Fintype.bijective_iff_surjective_and_card f).2 ⟨fun j => ?_, rfl⟩
      have hcard : (Finset.univ.filter fun i : Fin n => f i = j).card = 1 := by
        rw [Finset.card_filter]
        simpa only [sum_apply, Finsupp.coe_equivFunOnFinite_symm, Finsupp.single_apply,
          eq_comm (a := j)] using congrArg (fun g : Fin n →₀ ℕ => g j) h
      obtain ⟨i, hi⟩ := Finset.card_pos.1 (hcard.symm ▸ Nat.zero_lt_one)
      exact ⟨i, (Finset.mem_filter.1 hi).2⟩
    · intro h
      ext j
      obtain ⟨i₀, hi₀⟩ := h.2 j
      rw [sum_apply, Finsupp.coe_equivFunOnFinite_symm, Finset.sum_eq_single i₀]
      · simp [hi₀]
      · exact fun i _ hne => by
          simp [show j ≠ f i from fun hfi => hne (h.1 (hfi.symm.trans hi₀.symm))]
      · exact fun hnot => absurd (Finset.mem_univ i₀) hnot
  rw [hexp, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial, fun f => eq_comm.trans (hbij_iff f)]
  rw [← Finset.sum_filter, ← permanent_transpose, permanent]
  refine Finset.sum_bij (fun f hf => Equiv.ofBijective f (Finset.mem_filter.1 hf).2)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ heq => funext fun i => congrArg (fun σ : Equiv.Perm (Fin n) => σ i) heq)
    (fun σ _ => ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_univ _, σ.bijective⟩, by ext i; rfl⟩)
    fun _ _ => rfl

private theorem rowLinearProd_isRealStable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin n)) : IsRealStable (rowLinearProd A) := by
  refine Or.inr fun z hz => ?_
  rw [rowLinearProd, map_prod]
  refine Finset.prod_ne_zero_iff.2 fun i _ hzero => ?_
  have him_pos : 0 < (MvPolynomial.aeval z
      (∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X j)).im := by
    simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Complex.coe_algebraMap, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, 0 < A i j₀ := by
      by_contra! hall
      have h0 : ∑ j : Fin n, A i j = 0 :=
        Finset.sum_eq_zero fun j _ => le_antisymm (hall j) (nonneg_of_mem_doublyStochastic hA)
      linarith [sum_row_of_mem_doublyStochastic hA i]
    exact Finset.sum_pos' (fun j _ => mul_nonneg (nonneg_of_mem_doublyStochastic hA) (hz j).le)
      ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ (hz j₀)⟩
  rw [hzero, Complex.zero_im] at him_pos
  exact lt_irrefl 0 him_pos

/-- Weighted AM-GM lower bound: `1 ≤ (rowLinearProd A).capacity` for doubly stochastic `A`. -/
theorem one_le_capacity_rowLinearProd {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin n)) : 1 ≤ (rowLinearProd A).capacity := by
  refine MvPolynomial.le_capacity_of_forall fun x hx => ?_
  rw [one_mul, rowLinearProd, map_prod]
  calc ∏ j : Fin n, x j
      = ∏ j : Fin n, ∏ i : Fin n, (x j) ^ (A i j) := Finset.prod_congr rfl fun j _ => by
        rw [← Real.rpow_sum_of_pos (hx j), sum_col_of_mem_doublyStochastic hA j, Real.rpow_one]
    _ = ∏ i : Fin n, ∏ j : Fin n, (x j) ^ (A i j) := Finset.prod_comm
    _ ≤ ∏ i : Fin n, MvPolynomial.eval x
          (∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X j) :=
        Finset.prod_le_prod₀
          (fun i _ => Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hx j).le _) fun i _ => by
            simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
            exact Real.geom_mean_le_arith_mean_weighted Finset.univ (fun j => A i j) x
              (fun j _ => nonneg_of_mem_doublyStochastic hA)
              (sum_row_of_mem_doublyStochastic hA i) (fun j _ => (hx j).le)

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
  exact (le_mul_of_one_le_right (by positivity) (one_le_capacity_rowLinearProd hB)).trans
    (MvPolynomial.factorial_div_pow_mul_capacity_le_coeff (rowLinearProd_isRealStable hB)
      (rowLinearProd_coeff_nonneg fun _ _ => nonneg_of_mem_doublyStochastic hB)
      (rowLinearProd_isHomogeneous B))

/-- **Equality in van der Waerden's bound**: the uniform matrix `A i j = (card ι)⁻¹` has permanent
`(card ι)! / (card ι) ^ (card ι)`. -/
theorem permanent_uniform_eq_factorial_div_pow (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (Matrix.of fun _ _ : ι => ((Fintype.card ι : ℝ)⁻¹)).permanent =
      ((Fintype.card ι).factorial : ℝ) / (Fintype.card ι : ℝ) ^ Fintype.card ι := by
  simp only [permanent, of_apply, Finset.prod_const, Finset.card_univ, Finset.sum_const,
    Fintype.card_perm, nsmul_eq_mul, inv_pow, div_eq_mul_inv]

end Matrix
