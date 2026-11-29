/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Mathlib/Combinatorics/)

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import CslibFrontier.Foundations.Data.Matrix.Permanent.Blocks
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Monoid

/-!
# Van der Waerden's conjecture via Gurvits's capacity proof

For every `n × n` doubly stochastic real matrix `A`, the permanent satisfies

`n! / n ^ n ≤ A.permanent`,

with equality for the uniform doubly stochastic matrix `A i j = 1 / n`. This was conjectured by
van der Waerden and first proved by Egorychev [Egorychev1981] and Falikman [Falikman1981].

This file formalizes Gurvits's proof via real-stable polynomials and polynomial capacity
[Gurvits2008], following the exposition of Laurent and Schrijver [LaurentSchrijver2010]:

1. A real multivariate polynomial `p` is *real-stable* (`MvPolynomial.IsRealStable`) if either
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

* `MvPolynomial.IsRealStable`: real stability of a real multivariate polynomial.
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

namespace MvPolynomial

/-- A real multivariate polynomial `p` is *real-stable* if either `p = 0` or `p` has no zeros with
all coordinates in the open upper half-plane `{z : ℂ | 0 < z.im}`. -/
@[expose] def IsRealStable {σ : Type*} (p : MvPolynomial σ ℝ) : Prop :=
  p = 0 ∨ ∀ z : σ → ℂ, (∀ i, 0 < (z i).im) → MvPolynomial.aeval z p ≠ 0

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

private theorem aeval_ofReal_eq_eval {σ : Type*} (x : σ → ℝ) (q : MvPolynomial σ ℝ) :
    MvPolynomial.aeval (fun i => (x i : ℂ)) q = ((MvPolynomial.eval x q : ℝ) : ℂ) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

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

private theorem capacity_nonneg {σ : Type*} [Fintype σ] {p : MvPolynomial σ ℝ}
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

/-! ### Univariate Gauss–Lucas and Hurwitz limit lemma -/

/-- Univariate Gauss–Lucas on the upper half-plane: if `f : Polynomial ℂ` has no zeros with
strictly positive imaginary part, then neither does `f.derivative` unless `f.derivative = 0`. -/
private theorem gaussLucas_upperHalfPlane {f : Polynomial ℂ}
    (hf : ∀ z : ℂ, 0 < z.im → f.eval z ≠ 0) (hd : f.derivative ≠ 0)
    {z : ℂ} (hz : 0 < z.im) : f.derivative.eval z ≠ 0 := by
  have hf0 : f ≠ 0 := by rintro rfl; exact hd Polynomial.derivative_zero
  have hfz : f.eval z ≠ 0 := hf z hz
  have hsplits : f.Splits := IsAlgClosed.splits f
  have hlog := hsplits.eval_derivative_div_eval_of_ne_zero hfz
  have hroots_ne : f.roots ≠ 0 := by
    intro h0
    have heq := hsplits.eq_prod_roots
    rw [h0] at heq
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one] at heq
    exact hd (by rw [heq, Polynomial.derivative_C])
  have hterm_neg : ∀ r ∈ f.roots, (1 / (z - r)).im < 0 := by
    intro r hr
    have hfr : f.eval r = 0 := (Polynomial.mem_roots hf0).1 hr
    have hrim : r.im ≤ 0 := not_lt.1 fun hpos => hf r hpos hfr
    have hsub_im : 0 < (z - r).im := by simp only [Complex.sub_im]; linarith
    have hnsq : 0 < Complex.normSq (z - r) :=
      Complex.normSq_pos.2 fun h => by
        rw [h, Complex.zero_im] at hsub_im; exact lt_irrefl 0 hsub_im
    rw [one_div, Complex.inv_im, neg_div]
    exact neg_neg_of_pos (div_pos hsub_im hnsq)
  have hsum_neg : ((f.roots.map fun r => 1 / (z - r)).sum).im < 0 := by
    have him : ∀ s : Multiset ℂ, s ≠ 0 → (∀ w ∈ s, w.im < 0) → s.sum.im < 0 := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro h; exact absurd rfl h
      | cons a s ih =>
        intro _ hall
        rw [Multiset.sum_cons, Complex.add_im]
        have ha : a.im < 0 := hall a (Multiset.mem_cons_self a s)
        by_cases hs : s = 0
        · simp [hs, ha]
        · linarith [ih hs fun w hw => hall w (Multiset.mem_cons_of_mem hw)]
    exact him _ (by simpa using hroots_ne) fun w hw => by
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hw
      exact hterm_neg r hr
  rw [← hlog] at hsum_neg
  intro hdz
  rw [hdz, zero_div, Complex.zero_im] at hsum_neg
  exact lt_irrefl 0 hsum_neg

/-- Hurwitz-style root-limit lemma on `{z : ℂ | 0 < z.im}` proved via the maximum modulus
principle: if a bounded-degree family `P : ℝ → Polynomial ℂ` has no roots in the open upper
half-plane for `ε > 0` and converges coefficient-wise to a nonzero polynomial `P₀` as `ε → 0⁺`,
then `P₀` also has no roots in the open upper half-plane. -/
private theorem hurwitz_upperHalfPlane {P : ℝ → Polynomial ℂ} {P₀ : Polynomial ℂ} (D : ℕ)
    (hdeg : ∀ ε > 0, (P ε).natDegree ≤ D) (hdeg₀ : P₀.natDegree ≤ D)
    (hlim : ∀ k, Tendsto (fun ε => (P ε).coeff k) (𝓝[>] 0) (𝓝 (P₀.coeff k)))
    (hno : ∀ ε > 0, ∀ s : ℂ, 0 < s.im → (P ε).eval s ≠ 0) (hP₀ : P₀ ≠ 0)
    {z₀ : ℂ} (hz₀ : 0 < z₀.im) : P₀.eval z₀ ≠ 0 := by
  intro hz0
  have hrad : ∃ r ∈ Set.Ioo (0 : ℝ) z₀.im, ∀ s ∈ Metric.sphere z₀ r, P₀.eval s ≠ 0 := by
    let bad : Set ℝ := (fun a : ℂ => dist a z₀) '' (P₀.roots.toFinset : Set ℂ)
    have hfin : bad.Finite := (Finset.finite_toSet _).image _
    have hinf : (Set.Ioo (0 : ℝ) z₀.im).Infinite := Set.Ioo_infinite hz₀
    obtain ⟨r, hr_mem, hr_nbad⟩ := (hinf.sdiff hfin).nonempty
    refine ⟨r, hr_mem, fun s hs hzero => hr_nbad ?_⟩
    refine ⟨s, ?_, Metric.mem_sphere.1 hs⟩
    exact Finset.mem_coe.2 (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hP₀).2 hzero))
  obtain ⟨r, ⟨hr_pos, hr_lt⟩, hne_sphere⟩ := hrad
  have hne_sp : (Metric.sphere z₀ r).Nonempty :=
    ⟨z₀ + (r : ℂ), by simp [Complex.norm_real, abs_of_pos hr_pos]⟩
  obtain ⟨s_min, hs_min_mem, hs_min⟩ :=
    (isCompact_sphere z₀ r).exists_isMinOn hne_sp (P₀.continuous.norm.continuousOn)
  set m : ℝ := ‖P₀.eval s_min‖
  have hm_pos : 0 < m := norm_pos_iff.2 (hne_sphere s_min hs_min_mem)
  set M : ℝ := ‖z₀‖ + r
  have heval_diff : ∀ ε > 0, ∀ s ∈ Metric.closedBall z₀ r,
      ‖(P ε).eval s - P₀.eval s‖ ≤
        ∑ k ∈ Finset.range (D + 1), ‖(P ε).coeff k - P₀.coeff k‖ * M ^ k := by
    intro ε hε s hs
    have hs_norm : ‖s‖ ≤ M := by
      have hd : ‖s - z₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs
      calc ‖s‖ = ‖(s - z₀) + z₀‖ := by ring_nf
        _ ≤ ‖s - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ r + ‖z₀‖ := by linarith
        _ = M := by ring
    have hsub_deg : (P ε - P₀).natDegree ≤ D :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (hdeg ε hε) hdeg₀)
    have hsub_eval : (P ε).eval s - P₀.eval s =
        ∑ k ∈ Finset.range (D + 1), ((P ε).coeff k - P₀.coeff k) * s ^ k := by
      rw [← Polynomial.eval_sub, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hsub_deg)]
      refine Finset.sum_congr rfl fun k _ => by rw [Polynomial.coeff_sub]
    rw [hsub_eval]
    calc ‖∑ k ∈ Finset.range (D + 1), ((P ε).coeff k - P₀.coeff k) * s ^ k‖
        ≤ ∑ k ∈ Finset.range (D + 1), ‖((P ε).coeff k - P₀.coeff k) * s ^ k‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.range (D + 1), ‖(P ε).coeff k - P₀.coeff k‖ * ‖s‖ ^ k := by
          refine Finset.sum_congr rfl fun k _ => by rw [norm_mul, norm_pow]
      _ ≤ ∑ k ∈ Finset.range (D + 1), ‖(P ε).coeff k - P₀.coeff k‖ * M ^ k := by
          refine Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs_norm k) (norm_nonneg _)
  have htend : Tendsto
      (fun ε => ∑ k ∈ Finset.range (D + 1), ‖(P ε).coeff k - P₀.coeff k‖ * M ^ k)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.range (D + 1)) (a := fun _ => (0 : ℝ)) fun k _ => by
        have hsub := (hlim k).sub (tendsto_const_nhds (x := P₀.coeff k))
        have hk : Tendsto (fun ε => ‖(P ε).coeff k - P₀.coeff k‖) (𝓝[>] 0) (𝓝 0) := by
          simpa only [sub_self, norm_zero] using hsub.norm
        simpa only [zero_mul] using hk.mul_const (M ^ k)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∑ k ∈ Finset.range (D + 1), ‖(P ε).coeff k - P₀.coeff k‖ * M ^ k < m / 2 :=
    htend.eventually (gt_mem_nhds (half_pos hm_pos))
  obtain ⟨ε, hε_small, hε_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hball_im : ∀ s ∈ Metric.closedBall z₀ r, 0 < s.im := by
    intro s hs
    have hd : ‖s - z₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs
    have him : |s.im - z₀.im| ≤ r := by
      calc |s.im - z₀.im| = |(s - z₀).im| := by simp
        _ ≤ ‖s - z₀‖ := Complex.abs_im_le_norm _
        _ ≤ r := hd
    linarith [(abs_le.1 him).1]
  have hne_ball : ∀ s ∈ Metric.closedBall z₀ r, (P ε).eval s ≠ 0 :=
    fun s hs => hno ε hε_pos s (hball_im s hs)
  have hdiff : DiffContOnCl ℂ (fun s => ((P ε).eval s)⁻¹) (Metric.ball z₀ r) := by
    have hd : DifferentiableOn ℂ (fun s => ((P ε).eval s)⁻¹) (Metric.closedBall z₀ r) :=
      fun s hs => ((P ε).differentiableAt.inv (hne_ball s hs)).differentiableWithinAt
    rw [← closure_ball z₀ hr_pos.ne'] at hd
    exact hd.diffContOnCl
  have hfront : ∀ s ∈ frontier (Metric.ball z₀ r), ‖((P ε).eval s)⁻¹‖ ≤ (m / 2)⁻¹ := by
    intro s hs
    rw [frontier_ball z₀ hr_pos.ne'] at hs
    have hs_cb : s ∈ Metric.closedBall z₀ r := Metric.sphere_subset_closedBall hs
    have hdiff_lt : ‖(P ε).eval s - P₀.eval s‖ < m / 2 :=
      (heval_diff ε hε_pos s hs_cb).trans_lt hε_small
    have hm_le : m ≤ ‖P₀.eval s‖ := hs_min hs
    have hnorm_ge : m / 2 ≤ ‖(P ε).eval s‖ := by
      have htri := norm_sub_norm_le (P₀.eval s) ((P ε).eval s)
      rw [norm_sub_rev] at htri
      linarith
    rw [norm_inv]
    exact inv_anti₀ (half_pos hm_pos) hnorm_ge
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdiff hfront
    (by rw [closure_ball z₀ hr_pos.ne']; exact Metric.mem_closedBall_self hr_pos.le)
  have hz0_lt : ‖(P ε).eval z₀‖ < m / 2 := by
    have h := (heval_diff ε hε_pos z₀ (Metric.mem_closedBall_self hr_pos.le)).trans_lt hε_small
    simpa [hz0] using h
  have hpos_z0 : 0 < ‖(P ε).eval z₀‖ :=
    norm_pos_iff.2 (hne_ball z₀ (Metric.mem_closedBall_self hr_pos.le))
  rw [norm_inv] at hmax
  have hge : m / 2 ≤ ‖(P ε).eval z₀‖ := by
    have := inv_anti₀ (inv_pos.2 hpos_z0) hmax
    simpa using this
  linarith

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
    refine Polynomial.natDegree_pow_le.trans ?_
    have hlin : (Polynomial.C ((w j).re : ℂ) +
        Polynomial.C ((w j).im : ℂ) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    simpa using Nat.mul_le_mul_left (m j) hlin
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
    exact aeval_ofReal_eq_eval _ _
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
    (hs : p.IsRealStable) (hnn : ∀ m, 0 ≤ p.coeff m) :
    ((finSuccEquiv ℝ n p).coeff 0).IsRealStable := by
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
  have hne := hurwitz_upperHalfPlane p.totalDegree
    (fun ε _ => natDegree_sum_C_mul_rayPoly_le p w F.natDegree _)
    (rayPoly_coeff_finSuccEquiv_natDegree_le p w 0) hP_lim hP_no
    (rayPoly_ne_zero hq_nn hq0 hw) (z₀ := Complex.I) (by simp)
  rwa [eval_rayPoly_I] at hne

/-- The leading `X 0`-coefficient of a real-stable nonnegative-coefficient polynomial does not
vanish on the open upper half-plane (when nonzero). -/
private theorem leadingCoeff_finSuccEquiv_ne_zero {n : ℕ} {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hs : p.IsRealStable) (hnn : ∀ m, 0 ≤ p.coeff m) (hp0 : p ≠ 0)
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
  have hne := hurwitz_upperHalfPlane p.totalDegree
    (fun ε _ => natDegree_sum_C_mul_rayPoly_le p w d _)
    (rayPoly_coeff_finSuccEquiv_natDegree_le p w d) hP_lim hP_no
    (rayPoly_ne_zero hc_nn hc0 hw) (z₀ := Complex.I) (by simp)
  rwa [eval_rayPoly_I] at hne

/-- The partial derivative `pderiv 0 p` preserves real stability for polynomials with nonnegative
coefficients. -/
private theorem isRealStable_pderiv_zero {n : ℕ} {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hs : p.IsRealStable) (hnn : ∀ m, 0 ≤ p.coeff m) :
    (pderiv 0 p).IsRealStable := by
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
  exact gaussLucas_upperHalfPlane hf_no hf_deriv_ne (hz 0)

/-- The operator `p ↦ (finSuccEquiv ℝ n p).coeff 1` (i.e. `(∂p / ∂X_0)|_{X_0 = 0}`) preserves real
stability for polynomials with nonnegative coefficients. -/
private theorem isRealStable_coeff_one {n : ℕ} {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hs : p.IsRealStable) (hnn : ∀ m, 0 ≤ p.coeff m) :
    ((finSuccEquiv ℝ n p).coeff 1).IsRealStable := by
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
    (hs : p.IsRealStable) (hnn : ∀ m, 0 ≤ p.coeff m) (hp0 : p ≠ 0)
    {x : Fin n → ℝ} (hx : ∀ j, 0 < x j) :
    let g := Polynomial.map (MvPolynomial.eval x) (finSuccEquiv ℝ n p)
    g ≠ 0 ∧ g.Splits ∧ ∀ r ∈ g.roots, r ≤ 0 := by
  intro g
  rcases hs with rfl | hs_ne
  · exact absurd rfl hp0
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
  set F := finSuccEquiv ℝ n p
  set P₀ : Polynomial ℂ := g.map (algebraMap ℝ ℂ)
  have hP₀_ne : P₀ ≠ 0 := Polynomial.map_ne_zero_iff Complex.ofReal_injective |>.2 hg_ne
  let P : ℝ → Polynomial ℂ := fun ε =>
    Polynomial.map
      (MvPolynomial.aeval (fun j : Fin n => (x j : ℂ) + Complex.I * (ε : ℂ))).toRingHom F
  have hP_deg : ∀ ε > 0, (P ε).natDegree ≤ F.natDegree := fun _ _ => Polynomial.natDegree_map_le
  have hP0_deg : P₀.natDegree ≤ F.natDegree := by
    calc P₀.natDegree ≤ g.natDegree := Polynomial.natDegree_map_le
      _ ≤ F.natDegree := Polynomial.natDegree_map_le
  have hP_no : ∀ ε > 0, ∀ t : ℂ, 0 < t.im → (P ε).eval t ≠ 0 := by
    intro ε hε t ht
    rw [← aeval_finSuccEquiv]
    exact hs_ne _ (Fin.forall_iff_succ.2 ⟨ht, fun j => by simp [hε]⟩)
  have hP_lim : ∀ k, Tendsto (fun ε => (P ε).coeff k) (𝓝[>] 0) (𝓝 (P₀.coeff k)) := by
    intro k
    have hPk : ∀ ε : ℝ, (P ε).coeff k =
        MvPolynomial.aeval (fun j : Fin n => (x j : ℂ) + Complex.I * (ε : ℂ)) (F.coeff k) :=
      fun ε => by simp [P, Polynomial.coeff_map]
    have hP0k : P₀.coeff k = MvPolynomial.aeval (fun j : Fin n => (x j : ℂ)) (F.coeff k) := by
      simp only [P₀, g, Polynomial.coeff_map]
      exact (aeval_ofReal_eq_eval x (F.coeff k)).symm
    simp_rw [hPk, hP0k]
    have hcont : ∀ r : MvPolynomial (Fin n) ℝ, Continuous fun ε : ℝ =>
        MvPolynomial.aeval (fun j : Fin n => (x j : ℂ) + Complex.I * (ε : ℂ)) r := by
      intro r
      induction r using MvPolynomial.induction_on with
      | C a =>
        simp only [aeval_C]
        exact continuous_const
      | add p q hp hq =>
        simp only [map_add]
        exact Continuous.add hp hq
      | mul_X p j hp =>
        simp only [map_mul, aeval_X]
        exact Continuous.mul hp
          (Continuous.add continuous_const
            (Continuous.mul continuous_const Complex.continuous_ofReal))
    have ht := ((hcont (F.coeff k)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using ht
  have hno_pos : ∀ t : ℂ, 0 < t.im → P₀.eval t ≠ 0 :=
    fun t ht => hurwitz_upperHalfPlane F.natDegree hP_deg hP0_deg hP_lim hP_no hP₀_ne ht
  have hroots_real : ∀ r ∈ P₀.roots, r ∈ (algebraMap ℝ ℂ).range := by
    intro r hr
    have hr0 : P₀.eval r = 0 := (Polynomial.mem_roots hP₀_ne).1 hr
    have hle : r.im ≤ 0 := not_lt.1 fun hpos => hno_pos r hpos hr0
    have hge : 0 ≤ r.im := by
      by_contra hneg
      push Not at hneg
      have hconj_im : 0 < (starRingEnd ℂ r).im := by simp [hneg]
      have hconj0 : P₀.eval (starRingEnd ℂ r) = 0 := by
        have h1 : P₀.eval (starRingEnd ℂ r) = starRingEnd ℂ (P₀.eval r) := by
          simp only [P₀, Polynomial.eval_map]
          rw [Polynomial.hom_eval₂]
          congr 1
          ext a
          simp
        rw [h1, hr0, map_zero]
      exact hno_pos _ hconj_im hconj0
    have him0 : r.im = 0 := le_antisymm hle hge
    exact ⟨r.re, Complex.ext rfl (by simp [him0])⟩
  have hsplits : g.Splits :=
    Polynomial.Splits.of_splits_map_of_injective Complex.ofReal_injective (IsAlgClosed.splits P₀)
      hroots_real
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

/-- Monotonicity of `k ↦ (k / (k + 1)) ^ k`: it is antitone on `ℕ`. -/
private theorem antitone_div_succ_pow :
    Antitone fun k : ℕ => ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ k := by
  refine antitone_nat_of_succ_le fun k => ?_
  cases k with
  | zero => norm_num
  | succ m =>
    have hstep : ∀ n : ℕ, 1 ≤ n →
        (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) ^ (n + 1) ≤
          ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ n := by
      intro n hn
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have hn2_pos : (0 : ℝ) < (n + 2 : ℕ) := by positivity
      have hbern : 1 + (n : ℝ) * (-(1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) ≤
          (1 + (-(1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2)) ^ n := by
        refine one_add_mul_le_pow ?_ n
        have hsq : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
          nlinarith
        have hle1 : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 :=
          (div_le_one (by positivity)).2 hsq
        rw [neg_div]
        linarith
      have hbase : 1 + (-(1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) =
          ((n : ℝ) * ((n + 2 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) ^ 2 := by
        push_cast; field_simp; ring
      rw [hbase] at hbern
      have hmul : (1 : ℝ) ≤
          (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
            (1 + (n : ℝ) * (-(1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2)) := by
        apply sub_nonneg.1
        have hid : (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
              (1 + (n : ℝ) * (-(1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2)) - 1 =
            1 / ((n + 1 : ℕ) : ℝ) ^ 3 := by
          push_cast; field_simp; ring
        rw [hid]
        positivity
      have hcomb : (1 : ℝ) ≤
          (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
            (((n : ℝ) * ((n + 2 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) ^ 2) ^ n :=
        hmul.trans (mul_le_mul_of_nonneg_left hbern (by positivity))
      have hrew : (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
            (((n : ℝ) * ((n + 2 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) ^ 2) ^ n =
          (((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ n) /
            ((((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) ^ (n + 1)) := by
        have hsq : (((n + 1 : ℕ) : ℝ) ^ 2) ^ n = (((n + 1 : ℕ) : ℝ) ^ n) ^ 2 := by ring
        rw [div_pow, div_pow, div_pow, mul_pow, hsq,
          pow_succ (((n + 1 : ℕ) : ℝ)) n, pow_succ (((n + 2 : ℕ) : ℝ)) n]
        field_simp
      rw [hrew] at hcomb
      exact (one_le_div (by positivity)).1 hcomb
    exact hstep (m + 1) (Nat.succ_pos m)

/-- Univariate Gurvits inequality: if `g : Polynomial ℝ` splits with all roots `≤ 0`, has
nonnegative coefficients, degree at most `m ≥ 1`, and satisfies `c * t ≤ g(t)` for all `t > 0`
(with `0 ≤ c`), then `((m - 1) / m) ^ (m - 1) * c ≤ g.coeff 1`. -/
private theorem univariate_gurvits {g : Polynomial ℝ} {m : ℕ} {c : ℝ}
    (hm : 1 ≤ m) (hg0 : g ≠ 0) (hgnn : ∀ k, 0 ≤ g.coeff k) (hdeg : g.natDegree ≤ m)
    (hsplits : g.Splits) (hroots : ∀ r ∈ g.roots, r ≤ 0)
    (hc0 : 0 ≤ c) (hbound : ∀ t : ℝ, 0 < t → c * t ≤ g.eval t) :
    (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m - 1) * c ≤ g.coeff 1 := by
  have hfac_le_one : (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m - 1) ≤ 1 := by
    have hbase : ((m - 1 : ℕ) : ℝ) / (m : ℝ) ≤ 1 := by
      refine (div_le_one (by exact_mod_cast hm)).2 ?_
      exact_mod_cast Nat.sub_le m 1
    exact pow_le_one₀ (by positivity) hbase
  rcases eq_or_lt_of_le hc0 with rfl | hc_pos
  · simp [hgnn 1]
  by_cases ha0 : g.coeff 0 = 0
  · have hdivX : g = Polynomial.X * g.divX := by
      have h := Polynomial.X_mul_divX_add g
      rw [ha0, Polynomial.C_0, add_zero] at h
      exact h.symm
    have hle_pos : ∀ t : ℝ, 0 < t → c ≤ g.divX.eval t := by
      intro t ht
      have hb := hbound t ht
      rw [hdivX, Polynomial.eval_mul, Polynomial.eval_X, mul_comm c t] at hb
      exact le_of_mul_le_mul_left hb ht
    have hlim : Tendsto (fun t : ℝ => g.divX.eval t) (𝓝[>] 0) (𝓝 (g.divX.eval 0)) :=
      (g.divX.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
    have hc_le : c ≤ g.divX.eval 0 :=
      ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht => hle_pos t ht)
    have hcoeff1 : g.divX.eval 0 = g.coeff 1 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX]
    rw [hcoeff1] at hc_le
    calc (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m - 1) * c
        ≤ 1 * c := mul_le_mul_of_nonneg_right hfac_le_one hc0
      _ ≤ g.coeff 1 := by linarith
  · have ha0_pos : 0 < g.coeff 0 := lt_of_le_of_ne (hgnn 0) (Ne.symm ha0)
    set d : ℕ := g.natDegree
    have hcard : g.roots.card = d := hsplits.natDegree_eq_card_roots.symm
    by_cases hd0 : d = 0
    · exfalso
      have hconst : g = Polynomial.C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
      have hb := hbound (g.coeff 0 / c + 1) (by positivity)
      rw [hconst, Polynomial.eval_C, Polynomial.coeff_C_zero] at hb
      have : c * (g.coeff 0 / c + 1) = g.coeff 0 + c := by field_simp
      linarith
    by_cases hd1 : d = 1
    · have hlin : ∀ t : ℝ, g.eval t = g.coeff 0 + g.coeff 1 * t := by
        intro t
        rw [Polynomial.eval_eq_sum_range' (show g.natDegree < 2 by omega)]
        simp [Finset.sum_range_succ]
      have hc_le : c ≤ g.coeff 1 := by
        by_contra hlt
        push Not at hlt
        have hdiff : 0 < c - g.coeff 1 := sub_pos.2 hlt
        have hb := hbound (g.coeff 0 / (c - g.coeff 1) + 1) (by positivity)
        rw [hlin] at hb
        have : (c - g.coeff 1) * (g.coeff 0 / (c - g.coeff 1) + 1) =
            g.coeff 0 + (c - g.coeff 1) := by field_simp
        nlinarith
      calc (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m - 1) * c
          ≤ 1 * c := mul_le_mul_of_nonneg_right hfac_le_one hc0
        _ ≤ g.coeff 1 := by linarith
    have hd2 : 2 ≤ d := by omega
    have hroots_neg : ∀ r ∈ g.roots, r < 0 := by
      intro r hr
      refine lt_of_le_of_ne (hroots r hr) ?_
      intro hr0
      rw [hr0] at hr
      have h0 : g.eval 0 = 0 := (Polynomial.mem_roots hg0).1 hr
      rw [← Polynomial.coeff_zero_eq_eval_zero] at h0
      exact ha0 h0
    have heval_zero : g.eval 0 = g.coeff 0 := (Polynomial.coeff_zero_eq_eval_zero g).symm
    have hprod_factor : ∀ t : ℝ,
        g.eval t = g.coeff 0 * (g.roots.map fun r => 1 + (-r)⁻¹ * t).prod := by
      intro t
      rw [← heval_zero, hsplits.eval_eq_prod_roots, hsplits.eval_eq_prod_roots, mul_assoc]
      congr 1
      rw [← Multiset.prod_map_mul]
      congr 1
      refine Multiset.map_congr rfl fun r hr => ?_
      have hnr : -r ≠ 0 := neg_ne_zero.2 (hroots_neg r hr).ne
      calc t - r = (-r) * (1 + (-r)⁻¹ * t) := by
            rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hnr, one_mul]; ring
        _ = (0 - r) * (1 + (-r)⁻¹ * t) := by ring
    have hsum_inv : (g.roots.map fun r => (-r)⁻¹).sum = g.coeff 1 / g.coeff 0 := by
      have hder := hsplits.eval_derivative_div_eval_of_ne_zero (x := 0) (by rwa [heval_zero])
      have hd0_eq : g.derivative.eval 0 = g.coeff 1 := by
        rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
        simp
      rw [hd0_eq, heval_zero] at hder
      rw [hder]
      congr 1
      refine Multiset.map_congr rfl fun r _ => by simp [one_div]
    have ha1_pos : 0 < g.coeff 1 := by
      have hpos_sum : 0 < (g.roots.map fun r => (-r)⁻¹).sum := by
        obtain ⟨r₀, hr₀⟩ : ∃ r₀, r₀ ∈ g.roots :=
          Multiset.card_pos_iff_exists_mem.1 (by omega)
        have hpos_all : ∀ s : Multiset ℝ, (∀ x ∈ s, 0 < x) → s ≠ 0 → 0 < s.sum := by
          intro s
          induction s using Multiset.induction_on with
          | empty => intro _ h; exact absurd rfl h
          | cons a s ih =>
            intro hall _
            rw [Multiset.sum_cons]
            have ha := hall a (Multiset.mem_cons_self a s)
            by_cases hs : s = 0
            · simp [hs, ha]
            · linarith [ih (fun x hx => hall x (Multiset.mem_cons_of_mem hx)) hs]
        have hmap_ne : (g.roots.map fun r => (-r)⁻¹) ≠ 0 := by
          intro h0
          rw [Multiset.map_eq_zero] at h0
          rw [h0] at hr₀
          simp at hr₀
        refine hpos_all _ (fun y hy => ?_) hmap_ne
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hy
        exact inv_pos.2 (neg_pos.2 (hroots_neg r hr))
      rw [hsum_inv] at hpos_sum
      exact (div_pos_iff_of_pos_right ha0_pos).1 hpos_sum
    let rs : List ℝ := g.roots.toList
    have hrs_len : rs.length = d := by rw [Multiset.length_toList, hcard]
    let f : Fin d → ℝ := fun j => (-rs[j.val]'(by omega))⁻¹
    have hf_pos : ∀ j : Fin d, 0 < f j := fun j => by
      have hmem : rs[j.val]'(by omega) ∈ g.roots :=
        Multiset.mem_toList.1 (List.getElem_mem _)
      exact inv_pos.2 (neg_pos.2 (hroots_neg _ hmem))
    have hprod_fin : ∀ t : ℝ,
        (g.roots.map fun r => 1 + (-r)⁻¹ * t).prod = ∏ j : Fin d, (1 + f j * t) := by
      intro t
      rw [← Multiset.coe_toList g.roots, Multiset.map_coe, Multiset.prod_coe]
      change (rs.map fun r => 1 + (-r)⁻¹ * t).prod = ∏ j : Fin d, (1 + f j * t)
      rw [← Fin.prod_ofFn]
      congr 1
      apply List.ext_getElem (by simp [hrs_len])
      intro i hi₁ hi₂
      simp [f]
    have hsum_fin : ∑ j : Fin d, f j = g.coeff 1 / g.coeff 0 := by
      rw [← hsum_inv, ← Multiset.coe_toList g.roots, Multiset.map_coe, Multiset.sum_coe]
      change ∑ j : Fin d, f j = (rs.map fun r => (-r)⁻¹).sum
      rw [← Fin.sum_ofFn]
      congr 1
      apply List.ext_getElem (by simp [hrs_len])
      intro i hi₁ hi₂
      simp [f]
    have hamgm : ∀ t : ℝ, 0 < t →
        g.eval t ≤ g.coeff 0 * (1 + (g.coeff 1 / ((d : ℝ) * g.coeff 0)) * t) ^ d := by
      intro t ht
      rw [hprod_factor t, hprod_fin t]
      refine mul_le_mul_of_nonneg_left ?_ ha0_pos.le
      have hd_pos : (0 : ℝ) < d := by positivity
      have hw_sum : ∑ _ : Fin d, (1 / (d : ℝ)) = 1 := by
        simp [Finset.sum_const, hd_pos.ne']
      have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
        (fun _ : Fin d => (1 : ℝ) / d) (fun j => 1 + f j * t)
        (fun _ _ => by positivity) hw_sum (fun j _ => by linarith [mul_pos (hf_pos j) ht])
      have hlhs : ∏ j : Fin d, (1 + f j * t) ^ ((1 : ℝ) / d) =
          (∏ j : Fin d, (1 + f j * t)) ^ ((1 : ℝ) / d) :=
        Real.finsetProd_rpow Finset.univ _ (fun j _ => by linarith [mul_pos (hf_pos j) ht]) _
      have hrhs : ∑ j : Fin d, (1 / (d : ℝ)) * (1 + f j * t) =
          1 + (g.coeff 1 / ((d : ℝ) * g.coeff 0)) * t := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, mul_one, ← Finset.sum_mul, hsum_fin]
        field_simp
      rw [hlhs, hrhs] at hgm
      have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg fun j _ =>
        by linarith [mul_pos (hf_pos j) ht]) _) hgm d
      rw [one_div, Real.rpow_inv_natCast_pow
        (Finset.prod_nonneg fun j _ => by linarith [mul_pos (hf_pos j) ht]) (by omega)] at hpow
      exact hpow
    have hd1_pos : (0 : ℝ) < (d - 1 : ℕ) := by exact_mod_cast (show 0 < d - 1 by omega)
    have hd_pos : (0 : ℝ) < d := by positivity
    set t₀ : ℝ := (d : ℝ) * g.coeff 0 / (((d - 1 : ℕ) : ℝ) * g.coeff 1)
    have ht₀_pos : 0 < t₀ := by positivity
    have hstep : c * t₀ ≤ g.coeff 0 * ((d : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ d := by
      have h1 := (hbound t₀ ht₀_pos).trans (hamgm t₀ ht₀_pos)
      have hbase : 1 + (g.coeff 1 / ((d : ℝ) * g.coeff 0)) * t₀ = (d : ℝ) / ((d - 1 : ℕ) : ℝ) := by
        have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ d by omega)
        simp only [t₀, hcast]
        have hd1' : (d : ℝ) - 1 ≠ 0 := by rw [← hcast]; exact hd1_pos.ne'
        field_simp
        ring
      rwa [hbase] at h1
    have hbound_d : (((d - 1 : ℕ) : ℝ) / (d : ℝ)) ^ (d - 1) * c ≤ g.coeff 1 := by
      have h1 : c * ((d : ℝ) / ((d - 1 : ℕ) : ℝ)) ≤
          g.coeff 1 * ((d : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ d := by
        have hmul : g.coeff 0 * (c * ((d : ℝ) / ((d - 1 : ℕ) : ℝ))) ≤
            g.coeff 0 * (g.coeff 1 * ((d : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ d) := by
          have hrew : g.coeff 0 * (c * ((d : ℝ) / ((d - 1 : ℕ) : ℝ))) =
              g.coeff 1 * (c * t₀) := by
            simp only [t₀]; field_simp
          rw [hrew]
          calc g.coeff 1 * (c * t₀)
              ≤ g.coeff 1 * (g.coeff 0 * ((d : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ d) :=
                mul_le_mul_of_nonneg_left hstep ha1_pos.le
            _ = g.coeff 0 * (g.coeff 1 * ((d : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ d) := by ring
        exact le_of_mul_le_mul_left hmul ha0_pos
      have hpow_split : ((d : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ d =
          ((d : ℝ) / ((d - 1 : ℕ) : ℝ)) * ((d : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ (d - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [hpow_split] at h1
      have h2 : c ≤ g.coeff 1 * ((d : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ (d - 1) := by
        have h1' : ((d : ℝ) / ((d - 1 : ℕ) : ℝ)) * c ≤
            ((d : ℝ) / ((d - 1 : ℕ) : ℝ)) *
              (g.coeff 1 * ((d : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ (d - 1)) := by linarith
        exact le_of_mul_le_mul_left h1' (div_pos hd_pos hd1_pos)
      have hinv : (((d - 1 : ℕ) : ℝ) / (d : ℝ)) ^ (d - 1) *
          ((d : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ (d - 1) = 1 := by
        rw [← mul_pow]
        have : (((d - 1 : ℕ) : ℝ) / (d : ℝ)) * ((d : ℝ) / ((d - 1 : ℕ) : ℝ)) = 1 := by field_simp
        rw [this, one_pow]
      calc (((d - 1 : ℕ) : ℝ) / (d : ℝ)) ^ (d - 1) * c
          ≤ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) ^ (d - 1) *
              (g.coeff 1 * ((d : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ (d - 1)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = g.coeff 1 * ((((d - 1 : ℕ) : ℝ) / (d : ℝ)) ^ (d - 1) *
              ((d : ℝ) / ((d - 1 : ℕ) : ℝ)) ^ (d - 1)) := by ring
        _ = g.coeff 1 := by rw [hinv, mul_one]
    have hmono : (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m - 1) ≤
        (((d - 1 : ℕ) : ℝ) / (d : ℝ)) ^ (d - 1) := by
      have h := antitone_div_succ_pow (show d - 1 ≤ m - 1 by omega)
      dsimp only at h
      have hd_eq : (d - 1) + 1 = d := by omega
      have hm_eq : (m - 1) + 1 = m := by omega
      rwa [hd_eq, hm_eq] at h
    exact (mul_le_mul_of_nonneg_right hmono hc0).trans hbound_d

/-! ### Gurvits's theorem for homogeneous real-stable polynomials -/

/-- One-step capacity reduction: for a homogeneous degree-`(n + 1)` real-stable polynomial `p` in
`n + 1` variables with nonnegative coefficients, differentiating in `X 0` and setting `X 0 = 0`
multiplies the capacity by at least `(n / (n + 1)) ^ n`. -/
private theorem capacity_step {n : ℕ} {p : MvPolynomial (Fin (n + 1)) ℝ}
    (hs : p.IsRealStable) (hnn : ∀ m, 0 ≤ p.coeff m) (hhom : p.IsHomogeneous (n + 1)) :
    ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ n * p.capacity ≤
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
  have hdeg : g.natDegree ≤ n + 1 := by
    calc g.natDegree ≤ (finSuccEquiv ℝ n p).natDegree := Polynomial.natDegree_map_le
      _ = degreeOf 0 p := natDegree_finSuccEquiv p
      _ ≤ p.totalDegree := degreeOf_le_totalDegree p 0
      _ = n + 1 := hhom.totalDegree hp0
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
  have hgurv := univariate_gurvits (m := n + 1) (c := p.capacity * ∏ j, x j)
    (Nat.succ_pos n) hg0 hgnn hdeg hsplits hroots
    (mul_nonneg (capacity_nonneg hnn) (Finset.prod_nonneg fun j _ => (hx j).le)) hbound
  have hcoeff1 : g.coeff 1 = MvPolynomial.eval x ((finSuccEquiv ℝ n p).coeff 1) := by
    simp [g, Polynomial.coeff_map]
  rw [hcoeff1] at hgurv
  simpa only [Nat.add_sub_cancel, mul_assoc] using hgurv

/-- **Gurvits's capacity lower bound** [Gurvits2008], [LaurentSchrijver2010]: for any homogeneous
degree-`n` real-stable polynomial `p` in `n` variables with nonnegative coefficients,

`(n! / n ^ n) * p.capacity ≤ p.coeff (1, …, 1)`. -/
theorem factorial_div_pow_mul_capacity_le_coeff :
    ∀ {n : ℕ} {p : MvPolynomial (Fin n) ℝ},
      p.IsRealStable → (∀ m, 0 ≤ p.coeff m) → p.IsHomogeneous n →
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
    have hq_rs : q.IsRealStable := isRealStable_coeff_one hs hnn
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
private noncomputable def rowLinearProd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∏ i : Fin n, ∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X j

private theorem rowLinearProd_coeff_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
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

private theorem rowLinearProd_isHomogeneous {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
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

private theorem rowLinearProd_coeff_ones {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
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
        rw [Finset.sum_apply', Finset.card_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Finsupp.single_apply]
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
        rw [Finset.sum_apply', Finsupp.coe_equivFunOnFinite_symm] at hj
        have hcard : (Finset.univ.filter fun i : Fin n => f i = j).card = 1 := by
          rw [Finset.card_filter]
          simpa only [Finsupp.single_apply] using hj
        obtain ⟨i, hi⟩ := Finset.card_pos.1 (hcard.symm ▸ Nat.zero_lt_one)
        exact ⟨i, (Finset.mem_filter.1 hi).2⟩
      exact Finite.injective_iff_bijective.1 (Finite.surjective_iff_bijective.1 hsurj).1
    · intro h j
      rw [Finset.sum_apply', Finsupp.coe_equivFunOnFinite_symm]
      obtain ⟨i₀, hi₀⟩ := h.2 j
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀]
      · intro i _ hne
        have : f i ≠ j := fun hfi => hne (h.1 (hfi.trans hi₀.symm))
        simp [this]
      · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
  rw [← Finset.sum_filter, ← permanent_transpose, permanent]
  refine Finset.sum_nbij'
    (fun f => if hf : Function.Bijective f then Equiv.ofBijective f hf else 1)
    (fun σ => (σ : Fin n → Fin n)) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro σ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hbij_iff σ).2 σ.bijective
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hbf := (hbij_iff f).1 hf
    rw [dite_eq_left hbf]
    rfl
  · intro σ _
    ext i
    rw [dite_eq_left σ.bijective]
    rfl
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hbf := (hbij_iff f).1 hf
    rw [dite_eq_left hbf]
    rfl

private theorem rowLinearProd_isRealStable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ doublyStochastic ℝ (Fin n)) : (rowLinearProd A).IsRealStable := by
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

private theorem one_le_capacity_rowLinearProd {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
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
  have hperm : B.permanent = A.permanent := Matrix.permanent_submatrix_equiv e.symm A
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
