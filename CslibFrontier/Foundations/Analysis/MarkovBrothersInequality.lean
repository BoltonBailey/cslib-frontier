/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/SpecialFunctions/Trigonometric/Chebyshev/`)

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Set.Defs
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatDegree
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Topology.Algebra.Polynomial

/-!
# The Markov brothers' inequality

A real polynomial `p` of degree at most `n` with `|p| ≤ M` on `[-1, 1]` has `|p'| ≤ n² M` on
`[-1, 1]` (`Polynomial.abs_eval_derivative_le_sq_mul`), the inequality of A. A. Markov
([BorweinErdelyi1995], [Rivlin1990]). The proof combines two classical inequalities.

* **Schur's inequality**: a polynomial `q` of degree less than `n ≥ 1` with
  `√(1 - x²) |q(x)| ≤ M` on `[-1, 1]` has `|q| ≤ n M` there
  (`Polynomial.abs_eval_le_mul_of_sqrt_mul_abs_eval_le`). Where `√(1 - x²) ≥ sin (π / 2n) ≥ 1 / n`
  this is immediate. Beyond the largest zero `cos (π / 2n)` of the Chebyshev polynomial `T n`,
  interpolate `q` at the `n` zeros `ηₖ` of `T n`. There every Lagrange basis polynomial is
  `T n(x) / ((x - ηₖ) T n'(ηₖ))` with `T n(x) / (x - ηₖ) ≥ 0`, the identity
  `|T n'(ηₖ)| √(1 - ηₖ²) = n` turns the bound on `√(1 - ηₖ²) |q(ηₖ)|` into a bound on each term,
  and the terms add up to `M T n'(x) / n ≤ M T n'(1) / n = n M`.
* **Bernstein's inequality**: `√(1 - x²) |p'(x)| ≤ n M` on `[-1, 1]`
  (`Polynomial.sqrt_mul_abs_eval_derivative_le`). For `a ∈ [-1, 1]` and `b = √(1 - a²)`, the
  odd part `(p(ac + bs) - p(ac - bs)) / 2` of `p` along the circle `c² + s² = 1` is `s r(c)` for a
  polynomial `r` of degree less than `n` with `r(1) = b p'(a)`, read off the Taylor expansion of
  `p` at `ac`. Since `|ac ± bs| ≤ 1`, Schur's inequality at `1` bounds `r(1)`.

Schur's inequality applied to `p'` with Bernstein's bound gives Markov's.

Rescaled to an interval `[a, b]`, Bernstein's inequality reads
`√((x - a) (b - x)) |p'(x)| ≤ n M` (`Polynomial.sqrt_mul_abs_eval_derivative_le_Icc`) and Markov's
inequality reads `(b - a) |p'| ≤ 2 n² M` (`Polynomial.sub_mul_abs_eval_derivative_le`). A
polynomial of degree at most `d` whose values at
the integers `0, …, N` lie in `[b₁, b₂]` therefore has `(N - d²) |q'| ≤ d² (b₂ - b₁)` on `[0, N]`
(`Polynomial.sub_mul_abs_eval_derivative_le_of_forall_nat`): every point of `[0, N]` is within
`1/2` of an integer, so the largest value `c` of `|q'|` on `[0, N]` keeps `q` within `c / 2` of
`[b₁, b₂]`, and Markov's inequality gives `N c ≤ d² (b₂ - b₁ + c)`. The same argument bounds `q`
itself, `(N - d²) |q| ≤ N max |q(k)|` (`Polynomial.sub_mul_abs_eval_le_of_forall_nat`), the
bound of Ehlich and Zeller [EhlichZeller1964] (see also [CoppersmithRivlin1992]), and gives the
lemma behind the degree bounds of Nisan and Szegedy [NisanSzegedy1994]
(`Polynomial.mul_le_sq_mul_of_le_abs_eval_derivative`).

## Main results

* `Polynomial.abs_eval_le_mul_of_sqrt_mul_abs_eval_le`: Schur's inequality.
* `Polynomial.sqrt_mul_abs_eval_derivative_le`: Bernstein's inequality.
* `Polynomial.sqrt_mul_abs_eval_derivative_le_Icc`: Bernstein's inequality on an interval `[a, b]`.
* `Polynomial.abs_eval_derivative_le_sq_mul`: **the Markov brothers' inequality**, `|p'| ≤ n² M`.
* `Polynomial.sub_mul_abs_eval_derivative_le`: Markov's inequality on an interval `[a, b]`.
* `Polynomial.exists_max_abs_eval_Icc`: attainment of the maximum of `|p|` on `[a, b]`.
* `Polynomial.sub_mul_abs_eval_derivative_le_of_forall_nat`,
  `Polynomial.sub_mul_abs_eval_le_of_forall_nat`: polynomials bounded at the integers of `[0, N]`.
* `Polynomial.mul_le_sq_mul_of_le_abs_eval_derivative`: the Nisan–Szegedy lemma: if moreover
  `|q'(ξ)| ≥ c ≥ 0` at some `ξ ∈ [0, N]`, then `c N ≤ d² (c + b₂ - b₁)`.

## References

* [P. Borwein, T. Erdélyi, *Polynomials and Polynomial Inequalities*][BorweinErdelyi1995]
* [T. J. Rivlin, *Chebyshev Polynomials*][Rivlin1990]
* [H. Ehlich, K. Zeller, *Schwankung von Polynomen zwischen Gitterpunkten*][EhlichZeller1964]
* [D. Coppersmith, T. J. Rivlin, *The growth of polynomials bounded at equally spaced
  points*][CoppersmithRivlin1992]
* [N. Nisan, M. Szegedy, *On the degree of Boolean functions as real polynomials*][NisanSzegedy1994]
-/

public section

open Finset Real
open Set (Icc)

namespace Polynomial

/-! ### Schur's inequality -/

/-- The zeros `cos ((2k + 1) π / 2n)`, `k < n`, of the Chebyshev polynomial `T n`. -/
private noncomputable def chebyshevZero (n k : ℕ) : ℝ := cos ((2 * k + 1) * π / (2 * n))

private theorem injOn_chebyshevZero (n : ℕ) : Set.InjOn (chebyshevZero n) (range n) :=
  Finset.nodup_map_iff_injOn.1 (Chebyshev.roots_T_real_nodup n)

/-- The angle of a zero of `T n` lies in `[π / 2n, π]`. -/
private theorem angle_mem {n k : ℕ} (hk : k < n) :
    π / (2 * n) ≤ (2 * k + 1) * π / (2 * n) ∧ (2 * k + 1) * π / (2 * n) ≤ π := by
  have hn : (0 : ℝ) < 2 * n := by cast_linarith
  exact ⟨(div_le_div_iff_of_pos_right hn).2 (by cast_nlinarith [pi_pos]),
    (div_le_iff₀ hn).2 (by cast_nlinarith [pi_pos])⟩

/-- `T n = 2ⁿ⁻¹ ∏ₖ (X - ηₖ)` over the zeros `ηₖ` of `T n`. -/
private theorem T_eq_C_mul_nodal (n : ℕ) :
    Chebyshev.T ℝ n = C (2 ^ (n - 1)) * Lagrange.nodal (range n) (chebyshevZero n) := by
  have hroots : (Chebyshev.T ℝ n).roots = ((range n).image (chebyshevZero n)).val :=
    Chebyshev.roots_T_real n
  have hcard : Multiset.card (Chebyshev.T ℝ n).roots = (Chebyshev.T ℝ n).natDegree := by
    rw [hroots, Chebyshev.natDegree_T, Finset.card_val,
      Finset.card_image_of_injOn (injOn_chebyshevZero n), card_range, Int.natAbs_natCast]
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hcard]
  rw [Chebyshev.leadingCoeff_T, Int.natAbs_natCast, hroots, ← Finset.prod_eq_multiset_prod,
    Finset.prod_image (injOn_chebyshevZero n), Lagrange.nodal]

/-- At a zero `η` of `T n`, `|T n'(η)| √(1 - η²) = n`. -/
private theorem abs_eval_derivative_T_mul_sqrt {n k : ℕ} (hk : k < n) :
    |(derivative (Chebyshev.T ℝ n)).eval (chebyshevZero n k)| *
      √(1 - chebyshevZero n k ^ 2) = n := by
  obtain ⟨h₁, h₂⟩ := angle_mem hk
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  set θ := (2 * k + 1) * π / (2 * n) with hθ
  have hθ0 : 0 ≤ θ := (by positivity : 0 ≤ π / (2 * n)).trans h₁
  rw [chebyshevZero, ← hθ, ← sin_eq_sqrt_one_sub_cos_sq hθ0 h₂, ← abs_of_nonneg
    (sin_nonneg_of_nonneg_of_le_pi hθ0 h₂), ← abs_mul, Chebyshev.T_derivative_eq_U, eval_mul,
    mul_assoc, Chebyshev.U_real_cos]
  have hnθ : (n : ℝ) * θ = k * π + π / 2 := by
    rw [hθ]
    field_simp
  simp [hnθ, sin_add_pi_div_two, cos_nat_mul_pi]

/-- Schur's inequality beyond the largest zero `cos (π / 2n)` of `T n`, by Lagrange interpolation at
the zeros of `T n`. -/
private theorem abs_eval_le_mul_of_cos_le {n : ℕ} (hn : 0 < n) {q : ℝ[X]} (hq : q.natDegree < n)
    {M : ℝ} (hM : ∀ y ∈ Icc (-1 : ℝ) 1, √(1 - y ^ 2) * |q.eval y| ≤ M) {x : ℝ}
    (hx₁ : cos (π / (2 * n)) ≤ x) (hx₂ : x ≤ 1) : |q.eval x| ≤ n * M := by
  classical
  set s := range n
  set v := chebyshevZero n
  set c : ℝ := 2 ^ (n - 1)
  have hc : 0 < c := by positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hM0 : 0 ≤ M := (mul_nonneg (sqrt_nonneg _) (abs_nonneg _)).trans (hM 0 (by simp))
  have hinj := injOn_chebyshevZero n
  have hT' (y : ℝ) : (derivative (Chebyshev.T ℝ n)).eval y =
      c * (derivative (Lagrange.nodal s v)).eval y := by
    rw [T_eq_C_mul_nodal, derivative_C_mul, eval_mul, eval_C]
  have hdeg : q.degree < #s :=
    card_range n ▸ degree_le_natDegree.trans_lt (by exact_mod_cast hq)
  have hcos : 0 ≤ cos (π / (2 * n)) := cos_nonneg_of_mem_Icc
    ⟨by linarith [pi_pos, show (0 : ℝ) ≤ π / (2 * n) by positivity],
      div_le_div_of_nonneg_left pi_pos.le two_pos (by cast_linarith)⟩
  have hTx : (derivative (Chebyshev.T ℝ n)).eval x ≤ n ^ 2 := by
    have h := Chebyshev.abs_iterate_derivative_T_real_le n 1 (abs_le.2 ⟨by linarith, hx₂⟩)
    simp only [Function.iterate_one, Chebyshev.derivative_T_eval_one] at h
    exact_mod_cast (le_abs_self _).trans h
  calc |q.eval x|
      ≤ ∑ k ∈ s, |(Lagrange.basis s v k).eval x * q.eval (v k)| := by
        rw [Lagrange.eval_eq_sum_eval_basis_mul_eval hinj hdeg x]
        exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ s, c * M / n * ∏ j ∈ s.erase k, (x - v j) := by
        refine sum_le_sum fun k hk => ?_
        have hw : 0 ≤ ∏ j ∈ s.erase k, (x - v j) := prod_nonneg fun j hj =>
          sub_nonneg.2 (let ⟨h₁, h₂⟩ := angle_mem (mem_range.1 (mem_of_mem_erase hj))
            (cos_le_cos_of_nonneg_of_le_pi (by positivity) h₂ h₁).trans hx₁)
        have hd : ∏ j ∈ s.erase k, (v k - v j) ≠ 0 := prod_ne_zero_iff.2 fun j hj =>
          sub_ne_zero.2 fun h => (mem_erase.1 hj).1 (hinj (mem_of_mem_erase hj) hk h.symm)
        have h := abs_eval_derivative_T_mul_sqrt (mem_range.1 hk)
        rw [hT', Lagrange.eval_nodal_derivative_eval_node_eq hk, Lagrange.eval_nodal, abs_mul,
          abs_of_pos hc] at h
        have hwk : n * |q.eval (v k)| ≤ c * M * |∏ j ∈ s.erase k, (v k - v j)| := by
          have := mul_le_mul_of_nonneg_left (hM (v k) ⟨neg_one_le_cos _, cos_le_one _⟩)
            (by positivity : 0 ≤ c * |∏ j ∈ s.erase k, (v k - v j)|)
          dsimp only [v] at this ⊢
          rw [← mul_assoc, h] at this
          linarith
        rw [Lagrange.eval_basis, prod_div_distrib, abs_mul, abs_div, abs_of_nonneg hw,
          div_mul_eq_mul_div, div_le_iff₀ (abs_pos.2 hd), div_mul_eq_mul_div,
          div_mul_eq_mul_div, le_div_iff₀ hnR]
        nlinarith
    _ = M / n * (derivative (Chebyshev.T ℝ n)).eval x := by
        rw [← mul_sum, hT', Lagrange.derivative_nodal, eval_finsetSum]
        simp only [Lagrange.eval_nodal]
        ring
    _ ≤ M / n * n ^ 2 := by gcongr
    _ = n * M := by field_simp

/-- **Schur's inequality**: a real polynomial `q` of degree less than `n ≥ 1` with
`√(1 - x²) |q(x)| ≤ M` on `[-1, 1]` satisfies `|q(x)| ≤ n M` on `[-1, 1]`. -/
theorem abs_eval_le_mul_of_sqrt_mul_abs_eval_le {n : ℕ} (hn : 0 < n) {q : ℝ[X]}
    (hq : q.natDegree < n) {M : ℝ} (hM : ∀ y ∈ Icc (-1 : ℝ) 1, √(1 - y ^ 2) * |q.eval y| ≤ M)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : |q.eval x| ≤ n * M := by
  rcases le_or_gt (cos (π / (2 * n))) x with h | h
  · exact abs_eval_le_mul_of_cos_le hn hq hM h hx.2
  rcases le_or_gt x (-cos (π / (2 * n))) with h' | h'
  · simpa [eval_comp] using abs_eval_le_mul_of_cos_le hn (q := q.comp (-X)) (by nat_degree) (M := M)
      (fun y hy => by simpa [eval_comp] using hM (-y) ⟨neg_le_neg hy.2, neg_le.1 hy.1⟩)
      (le_neg.1 h') (neg_le.1 hx.1)
  · have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hsin : 1 / (n : ℝ) ≤ sin (π / (2 * n)) := by
      have := mul_le_sin (by positivity : (0 : ℝ) ≤ π / (2 * n))
        (div_le_div_of_nonneg_left pi_pos.le two_pos (by cast_linarith))
      rwa [show 2 / π * (π / (2 * n)) = 1 / n by field_simp] at this
    have h1 : 1 / n ≤ √(1 - x ^ 2) := Real.le_sqrt_of_sq_le
      (by nlinarith [sq_lt_sq' (by linarith) h, sin_sq_add_cos_sq (π / (2 * n)),
        show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity])
    calc |q.eval x| = n * (1 / n * |q.eval x|) := by field_simp
      _ ≤ n * (√(1 - x ^ 2) * |q.eval x|) := by gcongr
      _ ≤ n * M := mul_le_mul_of_nonneg_left (hM x hx) hnR.le

/-! ### Bernstein's inequality -/

/-- The odd part of `p` along the circle through `a + b i`: the polynomial `r` with
`s r(c) = (p(ac + bs) - p(ac - bs)) / 2` whenever `c² + s² = 1`. -/
private noncomputable def oddPart (p : ℝ[X]) (n : ℕ) (a b : ℝ) : ℝ[X] :=
  ∑ m ∈ range n, (hasseDeriv (2 * m + 1) p).comp (C a * X) * C (b ^ (2 * m + 1)) *
    (1 - X ^ 2) ^ m

private theorem natDegree_oddPart_lt {p : ℝ[X]} {n : ℕ} (hn : 0 < n) (hp : p.natDegree ≤ n)
    (a b : ℝ) : (oddPart p n a b).natDegree < n := by
  refine (natDegree_sum_le_of_forall_le _ _ fun m _ => ?_).trans_lt (Nat.sub_lt hn one_pos)
  by_cases hm : p.natDegree < 2 * m + 1
  · simp [hasseDeriv_eq_zero_of_lt_natDegree p _ hm]
  have := natDegree_hasseDeriv p (2 * m + 1)
  nat_degree

private theorem eval_oddPart_one {p : ℝ[X]} {n : ℕ} (hn : 0 < n) (a b : ℝ) :
    (oddPart p n a b).eval 1 = (derivative p).eval a * b := by
  rw [oddPart, eval_finsetSum, sum_eq_single_of_mem 0 (mem_range.2 hn) fun m _ hm => by
    simp [zero_pow hm]]
  simp [hasseDeriv_one]

/-- The defining identity of the odd part. -/
private theorem two_mul_mul_eval_oddPart {p : ℝ[X]} {n : ℕ} (hn : 0 < n) (hp : p.natDegree ≤ n)
    (a b c s : ℝ) (hs : s ^ 2 = 1 - c ^ 2) :
    2 * (s * (oddPart p n a b).eval c) = p.eval (a * c + b * s) - p.eval (a * c - b * s) := by
  have htaylor (y : ℝ) : p.eval (a * c + y) =
      ∑ j ∈ range (2 * n), (hasseDeriv j p).eval (a * c) * y ^ j := by
    rw [add_comm, ← taylor_eval,
      eval_eq_sum_range' (n := 2 * n) ((natDegree_taylor _ _).le.trans_lt (by omega))]
    simp only [taylor_coeff]
  rw [sub_eq_add_neg _ (b * s), htaylor, htaylor, ← sum_sub_distrib, Nat.mul_comm 2 n,
    Finset.sum_range_mul_blocks, oddPart, eval_finsetSum, mul_sum, mul_sum]
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, add_zero, Nat.mul_comm _ 2]
  refine sum_congr rfl fun m _ => ?_
  simp only [eval_mul, eval_comp, eval_C, eval_X, eval_pow, eval_sub, eval_one,
    Odd.neg_pow ⟨m, rfl⟩, Even.neg_pow ⟨m, two_mul m⟩, ← hs]
  ring

/-- **Bernstein's inequality**: a real polynomial `p` of degree at most `n` with `|p| ≤ M` on
`[-1, 1]` satisfies `√(1 - x²) |p'(x)| ≤ n M` on `[-1, 1]`. -/
theorem sqrt_mul_abs_eval_derivative_le {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) {M : ℝ}
    (hM : ∀ y ∈ Icc (-1 : ℝ) 1, |p.eval y| ≤ M) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    √(1 - x ^ 2) * |(derivative p).eval x| ≤ n * M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [derivative_of_natDegree_zero (Nat.le_zero.1 hp)]
  set b := √(1 - x ^ 2)
  have hb : b ^ 2 = 1 - x ^ 2 := sq_sqrt (by nlinarith [hx.1, hx.2])
  have hr : ∀ c ∈ Icc (-1 : ℝ) 1, √(1 - c ^ 2) * |(oddPart p n x b).eval c| ≤ M := by
    intro c hc
    set s := √(1 - c ^ 2)
    have hs : s ^ 2 = 1 - c ^ 2 := sq_sqrt (by nlinarith [hc.1, hc.2])
    have hcirc (σ : ℝ) (hσ : σ ^ 2 = 1) : x * c + σ * b * s ∈ Icc (-1 : ℝ) 1 := by
      rw [Set.mem_Icc, ← abs_le, ← sq_le_one_iff_abs_le_one]
      have key : (x * c + σ * b * s) ^ 2 + (x * s - σ * b * c) ^ 2 =
          (x ^ 2 + σ ^ 2 * b ^ 2) * (c ^ 2 + s ^ 2) := by ring
      rw [hσ, hb, hs] at key
      nlinarith [sq_nonneg (x * s - σ * b * c)]
    have h₁ := hM _ (by simpa only [one_mul] using hcirc 1 (one_pow 2))
    have h₂ := hM (x * c - b * s) (by
      simpa only [neg_one_mul, one_mul, neg_mul, ← sub_eq_add_neg] using hcirc (-1) (by norm_num))
    have hodd : |2 * (s * (oddPart p n x b).eval c)| ≤ 2 * M :=
      two_mul_mul_eval_oddPart hn hp x b c s hs ▸ (abs_sub _ _).trans (by linarith)
    rw [abs_mul, abs_two, abs_mul, abs_of_nonneg (sqrt_nonneg _)] at hodd
    linarith
  have h := abs_eval_le_mul_of_sqrt_mul_abs_eval_le hn (natDegree_oddPart_lt hn hp x b) hr
    (x := 1) ⟨by norm_num, le_rfl⟩
  rwa [eval_oddPart_one hn, abs_mul, abs_of_nonneg (sqrt_nonneg _), mul_comm] at h

/-! ### Markov's inequality -/

/-- **The Markov brothers' inequality**: a real polynomial `p` of degree at most `n` with `|p| ≤ M`
on `[-1, 1]` satisfies `|p'| ≤ n² M` on `[-1, 1]`. -/
theorem abs_eval_derivative_le_sq_mul {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) {M : ℝ}
    (hM : ∀ y ∈ Icc (-1 : ℝ) 1, |p.eval y| ≤ M) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |(derivative p).eval x| ≤ n ^ 2 * M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [derivative_of_natDegree_zero (Nat.le_zero.1 hp)]
  simpa only [← mul_assoc, ← sq] using abs_eval_le_mul_of_sqrt_mul_abs_eval_le hn
    ((natDegree_derivative_le p).trans_lt (by omega))
    (fun y hy => sqrt_mul_abs_eval_derivative_le hp hM hy) hx

/-- Affine rescaling of `p` from `[a, b]` (`a < b`) to `[-1, 1]`, preserving degree and the uniform
bound `M` while scaling `p'` by `(b - a) / 2` and mapping `1 - t²` to
`(x - a) (b - x) / ((b - a) / 2)²`. -/
private theorem exists_rescale_Icc {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) {a b M : ℝ}
    (hab : a < b) (hM : ∀ y ∈ Icc a b, |p.eval y| ≤ M) {x : ℝ} (hx : x ∈ Icc a b) :
    ∃ (q : ℝ[X]) (t : ℝ), q.natDegree ≤ n ∧ (∀ s ∈ Icc (-1 : ℝ) 1, |q.eval s| ≤ M) ∧
      t ∈ Icc (-1 : ℝ) 1 ∧
      |(derivative q).eval t| = (b - a) / 2 * |(derivative p).eval x| ∧
      1 - t ^ 2 = (x - a) * (b - x) / ((b - a) / 2) ^ 2 := by
  set L : ℝ[X] := C ((b - a) / 2) * X + C ((a + b) / 2)
  have hba : 0 < b - a := sub_pos.2 hab
  set t := (2 * x - a - b) / (b - a)
  have hLt : L.eval t = x := by
    simp only [L, t, eval_add, eval_mul, eval_C, eval_X]
    field_simp
    ring
  refine ⟨p.comp L, t, by nat_degree,
    fun s ⟨hs₁, hs₂⟩ => by
      simpa only [eval_comp, L, eval_add, eval_mul, eval_C, eval_X] using
        hM _ ⟨by nlinarith, by nlinarith⟩,
    ⟨(le_div_iff₀ hba).2 (by linarith [hx.1]), (div_le_iff₀ hba).2 (by linarith [hx.2])⟩, ?_, ?_⟩
  · rw [derivative_comp, eval_mul, eval_comp, hLt,
      show (derivative L).eval t = (b - a) / 2 by simp [L], abs_mul, abs_of_pos (by positivity),
      mul_comm]
  · dsimp only [t]
    field_simp [hba.ne']
    ring

/-- **Bernstein's inequality on an interval**: a real polynomial `p` of degree at most `n` with
`|p| ≤ M` on `[a, b]` satisfies `√((x - a) * (b - x)) * |p'(x)| ≤ n * M` on `[a, b]`. -/
theorem sqrt_mul_abs_eval_derivative_le_Icc {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n)
    {a b M : ℝ} (hM : ∀ y ∈ Icc a b, |p.eval y| ≤ M) {x : ℝ} (hx : x ∈ Icc a b) :
    √((x - a) * (b - x)) * |(derivative p).eval x| ≤ n * M := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with rfl | hab
  · have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x hx)
    simp only [le_antisymm hx.2 hx.1, sub_self, mul_zero, sqrt_zero, zero_mul]
    positivity
  · obtain ⟨q, t, hdeg, hbound, ht, hderiv, h1mt2⟩ := exists_rescale_Icc hp hab hM hx
    have hba : 0 < (b - a) / 2 := by linarith
    have h := sqrt_mul_abs_eval_derivative_le hdeg hbound ht
    rw [h1mt2, sqrt_div (mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hx.2)), sqrt_sq hba.le,
      hderiv, ← mul_assoc, div_mul_cancel₀ _ hba.ne'] at h
    exact h

/-- **Markov's inequality on an interval**: a real polynomial `p` of degree at most `n` with
`|p| ≤ M` on `[a, b]` satisfies `(b - a) |p'| ≤ 2 n² M` on `[a, b]`. -/
theorem sub_mul_abs_eval_derivative_le {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) {a b M : ℝ}
    (hab : a < b) (hM : ∀ y ∈ Icc a b, |p.eval y| ≤ M) {x : ℝ} (hx : x ∈ Icc a b) :
    (b - a) * |(derivative p).eval x| ≤ 2 * n ^ 2 * M := by
  obtain ⟨q, t, hdeg, hbound, ht, hderiv, -⟩ := exists_rescale_Icc hp hab hM hx
  have h := abs_eval_derivative_le_sq_mul hdeg hbound ht
  linarith

/-- Any real polynomial attains a maximum of `|p.eval x|` on a nonempty closed interval
`[a, b]`. -/
theorem exists_max_abs_eval_Icc (p : ℝ[X]) {a b : ℝ} (hab : a ≤ b) :
    ∃ x₀ ∈ Icc a b, ∀ x ∈ Icc a b, |p.eval x| ≤ |p.eval x₀| :=
  isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hab)
    (continuous_abs.comp p.continuous).continuousOn

/-! ### Polynomials bounded at the integers -/

/-- The largest value `c` of `|q'|` on `[0, N]` satisfies `N c ≤ d² (b₂ - b₁ + c)` when the
values of `q` at the integers of `[0, N]` lie in `[b₁, b₂]`, and `q` stays within `c / 2` of
`[b₁, b₂]` on `[0, N]`. -/
private theorem exists_max_abs_eval_derivative {d N : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ d)
    (hN : 0 < N) {b₁ b₂ : ℝ} (hb : ∀ k : ℕ, k ≤ N → q.eval (k : ℝ) ∈ Icc b₁ b₂) :
    ∃ c, (∀ y ∈ Icc (0 : ℝ) N, |(derivative q).eval y| ≤ c) ∧
      N * c ≤ d ^ 2 * (b₂ - b₁ + c) ∧
      ∀ y ∈ Icc (0 : ℝ) N, |q.eval y - (b₁ + b₂) / 2| ≤ (b₂ - b₁ + c) / 2 := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨y₀, hy₀, hmax⟩ := exists_max_abs_eval_Icc (derivative q) hNR.le
  set c := |(derivative q).eval y₀|
  have hval (y : ℝ) (hy : y ∈ Icc (0 : ℝ) N) : |q.eval y - (b₁ + b₂) / 2| ≤ (b₂ - b₁ + c) / 2 := by
    set k := ⌊y + 1 / 2⌋₊
    have hk₁ : (k : ℝ) ≤ y + 1 / 2 := Nat.floor_le (by linarith [hy.1])
    have hk₂ : y + 1 / 2 < k + 1 := Nat.lt_floor_add_one _
    have hkN : k ≤ N :=
      Nat.lt_succ_iff.1 (by exact_mod_cast (by linarith [hy.2] : (k : ℝ) < N + 1))
    have hmvt := (convex_Icc (0 : ℝ) N).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := q.eval) (fun z _ => (q.hasDerivAt z).hasDerivWithinAt) hmax
      ⟨k.cast_nonneg, by exact_mod_cast hkN⟩ hy
    simp only [Real.norm_eq_abs] at hmvt
    have hyk : |y - k| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have h0 : 0 ≤ c := abs_nonneg _
    rw [abs_le] at hmvt ⊢
    constructor <;> nlinarith [(hb k hkN).1, (hb k hkN).2, abs_nonneg (y - k)]
  refine ⟨c, hmax, ?_, hval⟩
  have h := sub_mul_abs_eval_derivative_le (p := q - C ((b₁ + b₂) / 2))
    (natDegree_sub_C.le.trans hq) hNR (fun y hy => by simpa using hval y hy) hy₀
  rw [derivative_sub, derivative_C, sub_zero, sub_zero] at h
  linarith

/-- **Polynomials bounded at the integers, derivative form**: a real polynomial `q` of degree at
most `d` whose values at the integers `0, …, N` lie in `[b₁, b₂]` satisfies
`(N - d²) |q'| ≤ d² (b₂ - b₁)` on `[0, N]`. -/
theorem sub_mul_abs_eval_derivative_le_of_forall_nat {d N : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ d)
    (hN : 0 < N) {b₁ b₂ : ℝ} (hb : ∀ k : ℕ, k ≤ N → q.eval (k : ℝ) ∈ Icc b₁ b₂) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) N) : (N - d ^ 2) * |(derivative q).eval x| ≤ d ^ 2 * (b₂ - b₁) := by
  obtain ⟨c, hc, hNc, -⟩ := exists_max_abs_eval_derivative hq hN hb
  have hB : 0 ≤ b₂ - b₁ := by linarith [(hb 0 (Nat.zero_le _)).1, (hb 0 (Nat.zero_le _)).2]
  rcases le_or_gt ((N : ℝ) - d ^ 2) 0 with h | h <;>
    nlinarith [hc x hx, abs_nonneg ((derivative q).eval x), sq_nonneg (d : ℝ)]

/-- **The Ehlich–Zeller bound**: a real polynomial `q` of degree at most `d` with `|q| ≤ B` at the
integers `0, …, N` satisfies `(N - d²) |q| ≤ N B` on `[0, N]`; for `d² < N` this bounds `q` on the
whole interval [EhlichZeller1964], [CoppersmithRivlin1992]. -/
theorem sub_mul_abs_eval_le_of_forall_nat {d N : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ d) (hN : 0 < N)
    {B : ℝ} (hb : ∀ k : ℕ, k ≤ N → |q.eval (k : ℝ)| ≤ B) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) N) :
    (N - d ^ 2) * |q.eval x| ≤ N * B := by
  obtain ⟨c, hc, hNc, hval⟩ := exists_max_abs_eval_derivative hq hN (b₁ := -B) (b₂ := B)
    fun k hk => abs_le.1 (hb k hk)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0 (Nat.zero_le _))
  have hq' : |q.eval x| ≤ (B - -B + c) / 2 := by simpa using hval x hx
  have h0 : 0 ≤ c := (abs_nonneg _).trans (hc x hx)
  rcases le_or_gt ((N : ℝ) - d ^ 2) 0 with h | h <;>
    cast_nlinarith [abs_nonneg (q.eval x)]

/-- **The Nisan–Szegedy lemma**: a real polynomial `q` of degree at most `d` whose values at the
integers `0, …, N` lie in `[b₁, b₂]`, and with `|q'(ξ)| ≥ c ≥ 0` at some `ξ ∈ [0, N]`, satisfies
`c N ≤ d² (c + (b₂ - b₁))` [NisanSzegedy1994]. -/
theorem mul_le_sq_mul_of_le_abs_eval_derivative {d N : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ d)
    (hN : 0 < N) {b₁ b₂ : ℝ} (hb : ∀ k : ℕ, k ≤ N → q.eval (k : ℝ) ∈ Icc b₁ b₂) {ξ c : ℝ}
    (hξ : ξ ∈ Icc (0 : ℝ) N) (hc : 0 ≤ c) (hcξ : c ≤ |(derivative q).eval ξ|) :
    c * N ≤ d ^ 2 * (c + (b₂ - b₁)) := by
  have h := sub_mul_abs_eval_derivative_le_of_forall_nat hq hN hb hξ
  have hB : 0 ≤ b₂ - b₁ := by linarith [(hb 0 (Nat.zero_le _)).1, (hb 0 (Nat.zero_le _)).2]
  rcases le_or_gt ((N : ℝ) - d ^ 2) 0 with h' | h' <;> nlinarith

end Polynomial
