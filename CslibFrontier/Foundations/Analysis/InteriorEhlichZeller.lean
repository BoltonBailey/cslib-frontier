/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
import CslibFrontier.Foundations.Algebra.BigOperators.Intervals
import CslibFrontier.Foundations.Analysis.MarkovBrothersInequality
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatDegree
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Interior Ehlich–Zeller bound at linear grid density

The classical Ehlich–Zeller inequality (`Polynomial.sub_mul_abs_eval_le_of_forall_nat`) bounds a
real polynomial `p` of degree at most `d` on the entire interval `[0, N]` from its values at the
integers `0, …, N`, provided the grid has quadratic density `N > d²` [EhlichZeller1964],
[CoppersmithRivlin1992]. Near the endpoints this quadratic threshold is sharp, as Lagrange basis
polynomials can grow exponentially when `N = Θ(d)`.

In the **interior** `[N / 4, 3 N / 4]`, however, **linear** grid density `N ≥ 320 d` already
suffices to bound `|p(x)| ≤ 2 B` (`Polynomial.abs_eval_le_two_mul_of_forall_nat_interior`).
The proof combines three elementary ingredients:

1. **Quasi-equispaced Lagrange coarse bound** (`Polynomial.abs_eval_le_coarse_of_forall_nat`):
   interpolating `p` at the `d + 1` integer nodes `kⱼ = ⌊j N / d⌋` yields the global bound
   `|p(x)| ≤ (d + 1) (5 / 2)^d B` on `[0, N]` whenever `10 d ≤ N`.
2. **Quadratic damping**: after rescaling `[0, N]` to `[-1, 1]`, multiplying by
   `W(t) = (1 - (4 / 9)(t - t₀)²)^(26 d)` preserves the value at `t₀ ∈ [-1 / 2, 1 / 2]`, stays
   in `[0, 1]` on `[-1, 1]`, and suppresses `|P(t) W(t)| ≤ B` on `|t| ≥ 7 / 8`.
3. **Bernstein's inequality** (`Polynomial.sqrt_mul_abs_eval_derivative_le`): if the maximum of
   `|P W|` on `[-1, 1]` is attained at `|t*| < 7 / 8`, then the segment to the nearest grid point
   lies in `[-15 / 16, 15 / 16]`, where `√(1 - t²) > 1 / 3`, so Bernstein's inequality and the
   mean value theorem force `M ≤ B + (159 d / N) M ≤ B + M / 2`.

## Main results

* `Polynomial.abs_eval_le_coarse_of_forall_nat`: coarse global bound `(d + 1) (5 / 2)^d B` on
  `[0, N]` for `10 d ≤ N`.
* `Polynomial.abs_eval_le_two_mul_of_forall_nat_interior`: interior bound `|p(x)| ≤ 2 B` on
  `[N / 4, 3 N / 4]` for `320 d ≤ N`.

## References

* [H. Ehlich, K. Zeller, *Schwankung von Polynomen zwischen Gitterpunkten*][EhlichZeller1964].
* [D. Coppersmith, T. J. Rivlin, *The growth of polynomials bounded at equally spaced
  points*][CoppersmithRivlin1992].
-/

public section

namespace Polynomial

open Finset

/-! ### Elementary product bounds for quasi-equispaced Lagrange interpolation -/

/-- Piecewise distance majorant around `m = ⌊u⌋₊`: `m + 1 - i` below `m`, `i - m` above `m`,
and `1` at `m`. -/
private def stepFactor (m i : ℕ) : ℝ :=
  if i < m then ((m + 1 - i : ℕ) : ℝ)
  else if m < i then ((i - m : ℕ) : ℝ) else 1

private theorem one_le_stepFactor (m i : ℕ) : (1 : ℝ) ≤ stepFactor m i := by
  unfold stepFactor
  split_ifs
  · exact_mod_cast (by omega : 1 ≤ m + 1 - i)
  · exact_mod_cast (by omega : 1 ≤ i - m)
  · exact le_rfl

private theorem abs_sub_add_inv_le_stepFactor {u a : ℝ} (hu₀ : 0 ≤ u) (ha : 0 < a) (i : ℕ) :
    |u - (i : ℝ)| + a⁻¹ ≤ (1 + a⁻¹) * stepFactor ⌊u⌋₊ i := by
  set m := ⌊u⌋₊
  have hm_le : (m : ℝ) ≤ u := Nat.floor_le hu₀
  have hu_lt : u < (m : ℝ) + 1 := Nat.lt_floor_add_one u
  have habs : |u - (i : ℝ)| ≤ stepFactor m i := by
    unfold stepFactor
    split_ifs with hlt hgt
    · rw [abs_of_nonneg (by cast_linarith), Nat.cast_sub (by omega : i ≤ m + 1)]
      cast_linarith
    · rw [abs_sub_comm, abs_of_nonneg (by cast_linarith), Nat.cast_sub hgt.le]
      cast_linarith
    · rw [show i = m by omega, abs_of_nonneg (by linarith)]
      linarith
  nlinarith [one_le_stepFactor m i, inv_pos.2 ha]

private theorem prod_stepFactor_eq_factorial {d m : ℕ} (hm : m ≤ d) :
    ∏ i ∈ range (d + 1), stepFactor m i = (((m + 1).factorial * (d - m).factorial : ℕ) : ℝ) := by
  rw [← prod_range_mul_prod_Ico _ (by omega : m ≤ d + 1),
    prod_eq_prod_Ico_succ_bot (by omega : m < d + 1),
    show stepFactor m m = 1 by simp [stepFactor], one_mul, Nat.cast_mul]
  congr 1
  · rw [prod_congr rfl (g := fun i => ((m + 1 - i : ℕ) : ℝ)) fun i hi => by
        simp only [stepFactor, mem_range.1 hi, ↓reduceIte],
      ← Nat.cast_prod]
    congr 1
    rw [← Finset.prod_range_reflect, ← Finset.prod_range_add_one_eq_factorial,
      Finset.prod_range_succ']
    simpa [Nat.zero_add, one_mul] using prod_congr rfl fun k hk => by
      have := mem_range.1 hk
      omega
  · rw [prod_congr rfl (g := fun i => ((i - m : ℕ) : ℝ)) fun i hi => by
        have hmi : m < i := (mem_Ico.1 hi).1
        simp only [stepFactor, show ¬ i < m by omega, hmi, ↓reduceIte],
      ← Nat.cast_prod, Finset.prod_Ico_sub_eq_factorial, Nat.add_sub_cancel]

private theorem prod_abs_sub_add_inv_le_factorial {d j : ℕ} (hj : j ≤ d) {u a : ℝ}
    (hu₀ : 0 ≤ u) (hud : u ≤ d) (ha : 0 < a) :
    ∏ i ∈ (range (d + 1)).erase j, (|u - (i : ℝ)| + a⁻¹) ≤
      (1 + a⁻¹) ^ d * ((d + 1).factorial : ℝ) := by
  set m := ⌊u⌋₊
  have hm_le_d : m ≤ d := Nat.floor_le_of_le hud
  have hsub : ∏ i ∈ (range (d + 1)).erase j, stepFactor m i ≤
      ∏ i ∈ range (d + 1), stepFactor m i := by
    have hmul := Finset.mul_prod_erase (range (d + 1)) (stepFactor m) (a := j)
      (mem_range.2 (by omega))
    have hnn : 0 ≤ ∏ i ∈ (range (d + 1)).erase j, stepFactor m i :=
      Finset.prod_nonneg fun i _ => zero_le_one.trans (one_le_stepFactor m i)
    nlinarith [one_le_stepFactor m j]
  have hchoose : (m + 1).factorial * (d - m).factorial ≤ (d + 1).factorial := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ d + 1 by omega)
    rw [show d + 1 - (m + 1) = d - m by omega] at h1
    nlinarith [Nat.choose_pos (show m + 1 ≤ d + 1 by omega)]
  calc ∏ i ∈ (range (d + 1)).erase j, (|u - (i : ℝ)| + a⁻¹)
      ≤ ∏ i ∈ (range (d + 1)).erase j, ((1 + a⁻¹) * stepFactor m i) := by
        gcongr with i
        exact abs_sub_add_inv_le_stepFactor hu₀ ha i
    _ = (1 + a⁻¹) ^ d * ∏ i ∈ (range (d + 1)).erase j, stepFactor m i := by
        rw [Finset.prod_mul_distrib, Finset.prod_const,
          card_erase_of_mem (mem_range.2 (by omega)), card_range, Nat.add_sub_cancel]
    _ ≤ (1 + a⁻¹) ^ d * ∏ i ∈ range (d + 1), stepFactor m i := by gcongr
    _ ≤ (1 + a⁻¹) ^ d * ((d + 1).factorial : ℝ) := by
        rw [prod_stepFactor_eq_factorial hm_le_d]
        gcongr

/-! ### Coarse global bound via quasi-equispaced Lagrange interpolation -/

private theorem quasiEquispaced_step_bounds {d N : ℕ} (hd : 0 < d) (hN : 10 * d ≤ N) :
    (10 : ℝ) ≤ (N : ℝ) / d ∧ 0 < (N : ℝ) / d ∧ 0 < 1 - ((N : ℝ) / d)⁻¹ := by
  have ha10 : (10 : ℝ) ≤ (N : ℝ) / d := (le_div_iff₀ (by positivity)).2 (by cast_linarith)
  have ha_inv : ((N : ℝ) / d)⁻¹ ≤ (10 : ℝ)⁻¹ := inv_anti₀ (by positivity) ha10
  exact ⟨ha10, by linarith, by linarith⟩

private theorem quasiEquispaced_node_bounds {d N : ℕ} (hd : 0 < d) (i : ℕ) :
    (i : ℝ) * ((N : ℝ) / d) - 1 < ((i * N / d : ℕ) : ℝ) ∧
      ((i * N / d : ℕ) : ℝ) ≤ (i : ℝ) * ((N : ℝ) / d) := by
  have hdR : (0 : ℝ) < d := by positivity
  have hq : ((i * N / d : ℕ) : ℝ) ≤ (i * N : ℝ) / d :=
    (le_div_iff₀ hdR).2 (by exact_mod_cast Nat.div_mul_le_self (i * N) d)
  have hlt : (i * N : ℝ) / d < ((i * N / d : ℕ) : ℝ) + 1 :=
    (div_lt_iff₀ hdR).2 (by cast_linarith [Nat.lt_mul_div_succ (i * N) hd])
  rw [← mul_div_assoc]
  exact ⟨by linarith, hq⟩

private theorem quasiEquispaced_nodes_injOn {d N : ℕ} (hd : 0 < d) (hN : 10 * d ≤ N) :
    Set.InjOn (fun i : ℕ => ((i * N / d : ℕ) : ℝ)) (range (d + 1)) := by
  obtain ⟨ha10, ha0, -⟩ := quasiEquispaced_step_bounds hd hN
  intro i _ j _ hij
  by_contra hne
  have hdiff : (1 : ℝ) ≤ |(j : ℝ) - (i : ℝ)| := by
    exact_mod_cast Int.one_le_abs (z := (j : ℤ) - (i : ℤ))
      (sub_ne_zero.mpr (by exact_mod_cast Ne.symm hne))
  have h1 := quasiEquispaced_node_bounds (N := N) hd i
  have h2 := quasiEquispaced_node_bounds (N := N) hd j
  have hbound : |(j : ℝ) - (i : ℝ)| * ((N : ℝ) / d) < 1 := by
    rw [← abs_of_pos ha0, ← abs_mul, sub_mul, abs_lt]
    exact ⟨by linarith, by linarith⟩
  nlinarith

private theorem quasiEquispaced_factor_le {d N i j : ℕ} (hd : 0 < d) (hN : 10 * d ≤ N)
    (hij : i ≠ j) (x : ℝ) :
    let a : ℝ := (N : ℝ) / (d : ℝ)
    let nodes : ℕ → ℝ := fun k => ((k * N / d : ℕ) : ℝ)
    |(x - nodes i) / (nodes j - nodes i)| ≤
      (|x / a - (i : ℝ)| + a⁻¹) / ((1 - a⁻¹) * |(j : ℝ) - (i : ℝ)|) := by
  intro a nodes
  obtain ⟨-, ha0, h1sub⟩ := quasiEquispaced_step_bounds hd hN
  have hge1 : (1 : ℝ) ≤ |(j : ℝ) - (i : ℝ)| := by
    exact_mod_cast Int.one_le_abs (z := (j : ℤ) - (i : ℤ))
      (sub_ne_zero.mpr (by exact_mod_cast Ne.symm hij))
  have hni := quasiEquispaced_node_bounds (N := N) hd i
  have hnj := quasiEquispaced_node_bounds (N := N) hd j
  have ha1 : a * a⁻¹ = 1 := mul_inv_cancel₀ ha0.ne'
  have hnum : |x - nodes i| ≤ a * (|x / a - (i : ℝ)| + a⁻¹) := by
    have htri := abs_sub_le x ((i : ℝ) * a) (nodes i)
    have h1 : |(i : ℝ) * a - nodes i| ≤ 1 := abs_le.2 ⟨by linarith [hni.2], by linarith [hni.1]⟩
    have hscale : |x - (i : ℝ) * a| = a * |x / a - (i : ℝ)| := by
      rw [show x - (i : ℝ) * a = a * (x / a - (i : ℝ)) by
        rw [mul_sub, mul_div_cancel₀ _ ha0.ne', mul_comm], abs_mul, abs_of_pos ha0]
    nlinarith only [htri, h1, hscale, ha1]
  have hden : a * ((1 - a⁻¹) * |(j : ℝ) - (i : ℝ)|) ≤ |nodes j - nodes i| := by
    have htri := abs_sub_abs_le_abs_sub ((j : ℝ) * a - (i : ℝ) * a) (nodes j - nodes i)
    have h1 : |((j : ℝ) * a - (i : ℝ) * a) - (nodes j - nodes i)| ≤ 1 :=
      abs_le.2 ⟨by linarith [hni.1, hnj.2], by linarith [hni.2, hnj.1]⟩
    have hscale : |(j : ℝ) * a - (i : ℝ) * a| = a * |(j : ℝ) - (i : ℝ)| := by
      rw [← sub_mul, abs_mul, abs_of_pos ha0, mul_comm]
    nlinarith only [htri, h1, hscale, ha1, hge1]
  rw [abs_div]
  exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq
    (mul_div_mul_left _ _ ha0.ne')

private theorem quasiEquispaced_lagrange_basis_le {d N j : ℕ} (hd : 0 < d) (hN : 10 * d ≤ N)
    (hjd : j ≤ d) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) N) :
    let a : ℝ := (N : ℝ) / (d : ℝ)
    |(Lagrange.basis (range (d + 1)) (fun i => ((i * N / d : ℕ) : ℝ)) j).eval x| ≤
      ((1 + a⁻¹) / (1 - a⁻¹)) ^ d * (d + 1 : ℝ) * ((d.choose j : ℕ) : ℝ) := by
  intro a
  obtain ⟨-, ha0, h1sub⟩ := quasiEquispaced_step_bounds hd hN
  have hu₀ : 0 ≤ x / a := div_nonneg hx.1 ha0.le
  have hud : x / a ≤ d := (div_le_iff₀ ha0).2 (by
    rw [show (d : ℝ) * a = N from mul_div_cancel₀ _ (by positivity)]
    exact hx.2)
  have hfac_pos : (0 : ℝ) < ((j.factorial * (d - j).factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos j) (Nat.factorial_pos (d - j))
  rw [Lagrange.eval_basis, abs_prod]
  calc ∏ i ∈ (range (d + 1)).erase j, |(x - ((i * N / d : ℕ) : ℝ)) /
          (((j * N / d : ℕ) : ℝ) - ((i * N / d : ℕ) : ℝ))|
      ≤ ∏ i ∈ (range (d + 1)).erase j,
          ((|x / a - (i : ℝ)| + a⁻¹) / ((1 - a⁻¹) * |(j : ℝ) - (i : ℝ)|)) := by
        gcongr with i hi
        exact quasiEquispaced_factor_le hd hN (mem_erase.1 hi).1 x
    _ = (∏ i ∈ (range (d + 1)).erase j, (|x / a - (i : ℝ)| + a⁻¹)) /
          ((1 - a⁻¹) ^ d * ((j.factorial * (d - j).factorial : ℕ) : ℝ)) := by
        rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
          card_erase_of_mem (mem_range.2 (by omega)), card_range, Nat.add_sub_cancel,
          Finset.prod_abs_sub_range_eq_factorial (by omega : j < d + 1), Nat.add_sub_cancel,
          Nat.cast_mul]
    _ ≤ ((1 + a⁻¹) ^ d * ((d + 1).factorial : ℝ)) /
          ((1 - a⁻¹) ^ d * ((j.factorial * (d - j).factorial : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right (prod_abs_sub_add_inv_le_factorial hjd hu₀ hud ha0)
          (by positivity)
    _ = ((1 + a⁻¹) / (1 - a⁻¹)) ^ d * (d + 1 : ℝ) * ((d.choose j : ℕ) : ℝ) := by
        rw [div_pow, mul_div_mul_comm, mul_assoc]
        congr 1
        rw [div_eq_iff hfac_pos.ne', Nat.factorial_succ,
          ← Nat.choose_mul_factorial_mul_factorial hjd]
        push_cast
        ring

/-- **Coarse global bound on `[0, N]`**: a real polynomial `p` of degree at most `d` bounded by
`B` at the integers `0, …, N` with `10 d ≤ N` satisfies `|p(x)| ≤ (d + 1) (5 / 2)^d B` on the
entire interval `[0, N]`. -/
theorem abs_eval_le_coarse_of_forall_nat {d N : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (hN : 10 * d ≤ N) {B : ℝ} (hB : ∀ k : ℕ, k ≤ N → |p.eval (k : ℝ)| ≤ B)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) N) :
    |p.eval x| ≤ (d + 1 : ℝ) * (5 / 2 : ℝ) ^ d * B := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hconst := eq_C_of_natDegree_eq_zero (Nat.le_zero.1 hp)
    have h0 := hB 0 (Nat.zero_le N)
    rw [hconst] at h0 ⊢
    simpa using h0
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (Nat.zero_le _))
  set a : ℝ := (N : ℝ) / (d : ℝ)
  obtain ⟨ha10, -, h1sub⟩ := quasiEquispaced_step_bounds hd hN
  set nodes : ℕ → ℝ := fun i => ((i * N / d : ℕ) : ℝ)
  have hdeg : p.degree < #(range (d + 1)) := by nat_degree
  rw [Lagrange.eval_eq_sum_eval_basis_mul_eval (quasiEquispaced_nodes_injOn hd hN) hdeg x]
  have hratio : 2 * ((1 + a⁻¹) / (1 - a⁻¹)) ≤ (5 / 2 : ℝ) := by
    have ha_inv : a⁻¹ ≤ (10 : ℝ)⁻¹ := inv_anti₀ (by positivity) ha10
    have : (1 + a⁻¹) / (1 - a⁻¹) ≤ 5 / 4 := (div_le_iff₀ h1sub).2 (by linarith)
    linarith
  calc |∑ j ∈ range (d + 1), (Lagrange.basis (range (d + 1)) nodes j).eval x * p.eval (nodes j)|
      ≤ ∑ j ∈ range (d + 1), |(Lagrange.basis (range (d + 1)) nodes j).eval x| * B := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
        rw [abs_mul]
        have hjN : j * N / d ≤ N :=
          Nat.div_le_of_le_mul (by nlinarith [Nat.lt_succ_iff.1 (mem_range.1 hj)])
        exact mul_le_mul_of_nonneg_left (hB _ hjN) (abs_nonneg _)
    _ ≤ ∑ j ∈ range (d + 1),
          (((1 + a⁻¹) / (1 - a⁻¹)) ^ d * (d + 1 : ℝ) * ((d.choose j : ℕ) : ℝ)) * B :=
        sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
          (quasiEquispaced_lagrange_basis_le hd hN (Nat.lt_succ_iff.1 (mem_range.1 hj)) hx) hB0
    _ = (d + 1 : ℝ) * (2 * ((1 + a⁻¹) / (1 - a⁻¹))) ^ d * B := by
        rw [← sum_mul, ← mul_sum,
          show ∑ j ∈ range (d + 1), ((d.choose j : ℕ) : ℝ) = 2 ^ d by
            exact_mod_cast Nat.sum_range_choose d, mul_pow]
        ring
    _ ≤ (d + 1 : ℝ) * (5 / 2 : ℝ) ^ d * B := by gcongr

/-! ### Damping inequality and Interior Ehlich–Zeller bound -/

private theorem damping_factor_le_one (d : ℕ) :
    (d + 1 : ℝ) * (5 / 2 : ℝ) ^ d * (15 / 16 : ℝ) ^ (26 * d) ≤ 1 := by
  have hpow : (5 / 2 : ℝ) ^ d * (15 / 16 : ℝ) ^ (26 * d) ≤ (1 / 2 : ℝ) ^ d := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) d
  calc (d + 1 : ℝ) * (5 / 2 : ℝ) ^ d * (15 / 16 : ℝ) ^ (26 * d)
      = (d + 1 : ℝ) * ((5 / 2 : ℝ) ^ d * (15 / 16 : ℝ) ^ (26 * d)) := by ring
    _ ≤ (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ d :=
        mul_le_mul (by exact_mod_cast Nat.lt_two_pow_self (n := d)) hpow
          (by positivity) (by positivity)
    _ = 1 := by
        rw [← mul_pow]
        norm_num

private theorem dampingPoly_eval_mem_Icc {d : ℕ} {t₀ t : ℝ}
    (ht₀ : t₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    let W : ℝ[X] := (1 - C (4 / 9 : ℝ) * (X - C t₀) ^ 2) ^ (26 * d)
    0 ≤ W.eval t ∧ W.eval t ≤ 1 := by
  intro W
  have hbase0 : 0 ≤ 1 - (4 / 9 : ℝ) * (t - t₀) ^ 2 := by nlinarith [ht.1, ht.2, ht₀.1, ht₀.2]
  have hbase1 : 1 - (4 / 9 : ℝ) * (t - t₀) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (t - t₀)]
  simpa [W] using And.intro (pow_nonneg hbase0 (26 * d)) (pow_le_one₀ hbase0 hbase1)

private theorem dampingPoly_tail_le {d N : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (hN : 10 * d ≤ N) {B t₀ t : ℝ} (hB : ∀ k : ℕ, k ≤ N → |p.eval (k : ℝ)| ≤ B)
    (ht₀ : t₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    (htail : 7 / 8 ≤ |t|) :
    let L : ℝ[X] := C ((N : ℝ) / 2) * X + C ((N : ℝ) / 2)
    let W : ℝ[X] := (1 - C (4 / 9 : ℝ) * (X - C t₀) ^ 2) ^ (26 * d)
    |(p.comp L * W).eval t| ≤ B := by
  intro L W
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (Nat.zero_le _))
  have hP_coarse : |(p.comp L).eval t| ≤ (d + 1 : ℝ) * (5 / 2 : ℝ) ^ d * B := by
    rw [eval_comp]
    exact abs_eval_le_coarse_of_forall_nat hp hN hB
      ⟨by simp only [L, eval_add, eval_mul, eval_C, eval_X]
          nlinarith only [ht.1, Nat.cast_nonneg (α := ℝ) N],
       by simp only [L, eval_add, eval_mul, eval_C, eval_X]
          nlinarith only [ht.2, Nat.cast_nonneg (α := ℝ) N]⟩
  have hsq : 9 / 64 ≤ (t - t₀) ^ 2 := by
    rcases le_abs.1 htail with h | h <;> nlinarith only [h, ht₀.1, ht₀.2]
  have hW_le : |W.eval t| ≤ (15 / 16 : ℝ) ^ (26 * d) := by
    rw [abs_of_nonneg (dampingPoly_eval_mem_Icc ht₀ ht).1]
    simpa [W] using pow_le_pow_left₀ (by nlinarith only [ht.1, ht.2, ht₀.1, ht₀.2])
      (by linarith only [hsq]) (26 * d)
  rw [eval_mul, abs_mul]
  calc |(p.comp L).eval t| * |W.eval t|
      ≤ ((d + 1 : ℝ) * (5 / 2 : ℝ) ^ d * (15 / 16 : ℝ) ^ (26 * d)) * B := by
        nlinarith [mul_le_mul hP_coarse hW_le (abs_nonneg _) (by positivity)]
    _ ≤ B := mul_le_of_le_one_left hB0 (damping_factor_le_one d)

private theorem interior_bernstein_deriv_le {d : ℕ} {Q : ℝ[X]} (hQ_deg : Q.natDegree ≤ 53 * d)
    {M t : ℝ} (hM_le : ∀ s ∈ Set.Icc (-1 : ℝ) 1, |Q.eval s| ≤ M)
    (ht_abs : |t| ≤ 15 / 16) :
    ‖(derivative Q).eval t‖ ≤ 159 * (d : ℝ) * M := by
  rw [Real.norm_eq_abs]
  have h := abs_le.1 ht_abs
  have hsqrt : (1 / 3 : ℝ) ≤ √(1 - t ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hbern := sqrt_mul_abs_eval_derivative_le hQ_deg hM_le (x := t) ⟨by linarith, by linarith⟩
  cast_nlinarith [abs_nonneg ((derivative Q).eval t)]

private theorem interior_max_le_two_mul_of_bernstein {d N : ℕ} {Q : ℝ[X]}
    (hQ_deg : Q.natDegree ≤ 53 * d) (hN : 320 * d ≤ N) (hd : 0 < d) {B M tstar : ℝ}
    (hQ_grid : ∀ k ≤ N, |Q.eval ((2 * (k : ℝ) - N) / N)| ≤ B)
    (hM_le : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |Q.eval t| ≤ M)
    (htstar : tstar ∈ Set.Icc (-1 : ℝ) 1) (htstar_eq : |Q.eval tstar| = M)
    (htail : |tstar| < 7 / 8) :
    M ≤ 2 * B := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hM0 : 0 ≤ M := htstar_eq ▸ abs_nonneg _
  set xstar : ℝ := (N : ℝ) / 2 * (tstar + 1)
  have hxstar : xstar ∈ Set.Icc (0 : ℝ) N :=
    ⟨show 0 ≤ (N : ℝ) / 2 * (tstar + 1) by nlinarith only [htstar.1, hNpos],
     show (N : ℝ) / 2 * (tstar + 1) ≤ N by nlinarith only [htstar.2, hNpos]⟩
  set k : ℕ := ⌊xstar + 1 / 2⌋₊
  have hk_le : (k : ℝ) ≤ xstar + 1 / 2 := Nat.floor_le (by linarith [hxstar.1])
  have hk_gt : xstar + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hkN : k ≤ N :=
    Nat.lt_succ_iff.1 (by exact_mod_cast (by linarith [hxstar.2] : (k : ℝ) < N + 1))
  set tk : ℝ := (2 * (k : ℝ) - (N : ℝ)) / (N : ℝ)
  have hdist : |tstar - tk| ≤ 1 / (N : ℝ) := by
    have hdiff_eq : tstar - tk = 2 * (xstar - (k : ℝ)) / (N : ℝ) := by
      simp only [xstar, tk]
      field_simp
      ring
    rw [hdiff_eq, abs_div, abs_of_pos hNpos, div_le_div_iff_of_pos_right hNpos, abs_mul, abs_two]
    linarith [abs_le.2 ⟨(by linarith : -(1 / 2 : ℝ) ≤ xstar - k), by linarith⟩]
  have htk_abs : |tk| ≤ 15 / 16 := by
    have hstep : |tk - tstar| ≤ 1 / 16 :=
      abs_sub_comm tk tstar ▸ hdist.trans
        (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 16 ≤ N)))
    linarith [abs_sub_abs_le_abs_sub tk tstar]
  have hderiv (t : ℝ) (ht : t ∈ Set.Icc (min tk tstar) (max tk tstar)) :
      ‖(derivative Q).eval t‖ ≤ 159 * (d : ℝ) * M := by
    refine interior_bernstein_deriv_le hQ_deg hM_le (abs_le.2 ?_)
    have h1 := abs_le.1 htk_abs
    have h2 := abs_le.1 htail.le
    exact ⟨(le_min h1.1 (by linarith [h2.1])).trans ht.1,
      ht.2.trans (max_le h1.2 (by linarith [h2.2]))⟩
  have hmvt :=
    (convex_Icc (min tk tstar) (max tk tstar)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Q.eval) (fun z _ => (Q.hasDerivAt z).hasDerivWithinAt) hderiv
      ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  simp only [Real.norm_eq_abs] at hmvt
  have htri : M ≤ |Q.eval tk| + |Q.eval tstar - Q.eval tk| := by
    simpa [htstar_eq] using abs_add_le (Q.eval tk) (Q.eval tstar - Q.eval tk)
  have hmul : 159 * (d : ℝ) * M * |tstar - tk| ≤ 1 / 2 * M := by
    calc 159 * (d : ℝ) * M * |tstar - tk|
        ≤ 159 * (d : ℝ) * M * (1 / (N : ℝ)) := mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = (159 * (d : ℝ) / (N : ℝ)) * M := by ring
      _ ≤ (1 / 2) * M := mul_le_mul_of_nonneg_right ((div_le_iff₀ hNpos).2 (by cast_linarith)) hM0
  nlinarith only [hmvt, htri, hmul, hQ_grid k hkN]

/-- **Interior Ehlich–Zeller bound (linear grid density)**: a real polynomial `p` of degree at most
`d` bounded by `B` at the integers `0, …, N` with `320 d ≤ N` satisfies `|p(x)| ≤ 2 B` on the
interior interval `[N / 4, 3 N / 4]`. -/
theorem abs_eval_le_two_mul_of_forall_nat_interior {d N : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (hN : 320 * d ≤ N) {B : ℝ} (hB : ∀ k : ℕ, k ≤ N → |p.eval (k : ℝ)| ≤ B)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc ((N : ℝ) / 4) (3 * (N : ℝ) / 4)) :
    |p.eval x₀| ≤ 2 * B := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hconst := eq_C_of_natDegree_eq_zero (Nat.le_zero.1 hp)
    have h0 := hB 0 (Nat.zero_le N)
    rw [hconst] at h0 ⊢
    simp only [eval_C] at h0 ⊢
    linarith [abs_nonneg (p.coeff 0)]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set L : ℝ[X] := C ((N : ℝ) / 2) * X + C ((N : ℝ) / 2)
  set t₀ : ℝ := (2 * x₀ - (N : ℝ)) / (N : ℝ)
  have ht₀ : t₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
    ⟨(le_div_iff₀ hNpos).2 (by linarith [hx₀.1]), (div_le_iff₀ hNpos).2 (by linarith [hx₀.2])⟩
  have hL_eval (y : ℝ) : L.eval ((2 * y - (N : ℝ)) / (N : ℝ)) = y := by
    simp only [L, eval_add, eval_mul, eval_C, eval_X]
    field_simp
    ring
  set W : ℝ[X] := (1 - C (4 / 9 : ℝ) * (X - C t₀) ^ 2) ^ (26 * d)
  set Q : ℝ[X] := p.comp L * W
  obtain ⟨tstar, htstar, hmax⟩ := exists_max_abs_eval_Icc Q (by norm_num : (-1 : ℝ) ≤ 1)
  have hQ_grid (k : ℕ) (hkN : k ≤ N) : |Q.eval ((2 * (k : ℝ) - N) / N)| ≤ B := by
    have htk : (2 * (k : ℝ) - N) / N ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨(le_div_iff₀ hNpos).2 (by cast_linarith), (div_le_iff₀ hNpos).2 (by cast_linarith)⟩
    have hW := dampingPoly_eval_mem_Icc (d := d) ht₀ htk
    rw [eval_mul, abs_mul, eval_comp, hL_eval, abs_of_nonneg hW.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hW.2).trans (hB k hkN)
  have hM_bound : |Q.eval tstar| ≤ 2 * B := by
    by_cases htail : 7 / 8 ≤ |tstar|
    · have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (Nat.zero_le _))
      exact (dampingPoly_tail_le hp (by omega) hB ht₀ htstar htail).trans (by linarith)
    · exact interior_max_le_two_mul_of_bernstein (by nat_degree) hN hd hQ_grid hmax htstar rfl
        (not_le.1 htail)
  rw [show |p.eval x₀| = |Q.eval t₀| by simp [Q, W, t₀, hL_eval]]
  exact (hmax t₀ ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩).trans hM_bound

end Polynomial
