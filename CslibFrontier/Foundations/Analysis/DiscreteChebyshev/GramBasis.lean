/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Foundations.Analysis.DiscreteChebyshev.GridsAndRodrigues
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalized Discrete Chebyshev (Gram) Polynomials

Constructs the orthonormal discrete Chebyshev (Gram) basis `gramPoly n d` (`d < n`) on the
interior uniform grid `dinSet n`, proves its three-term recurrence, basis expansion, and exact
product and two-sided quantitative formulas for the leading Gram coefficient of monomials `X^k`.

## Main definitions

* `Cslib.DiscreteChebyshev.gramInner`:
  normalized discrete inner product `(1 / n) ∑_{x ∈ dinSet n} p(x) q(x)`.
* `Cslib.DiscreteChebyshev.gramPoly`:
  the `d`-th orthonormal discrete Chebyshev polynomial (`d < n`).
* `Cslib.DiscreteChebyshev.gramAlpha`:
  recurrence coefficient `α_i` for the three-term relation.
* `Cslib.DiscreteChebyshev.gramCoeff`:
  the `d`-th discrete Chebyshev expansion coefficient `gramInner n p (gramPoly n d)`.

## Main results

* `gramInner_gramPoly`: orthonormality `(φ_i, φ_j) = δ_{ij}` for `i, j < n`.
* `eq_sum_gramCoeff`: expansion of any polynomial of degree `≤ k < n` in `{φ_0, ..., φ_k}`.
* `gramPoly_recurrence`: three-term recurrence relation for `gramPoly`.
* `gramCoeff_X_pow_eq`, `gramCoeff_X_pow_bounds`: exact formula and two-sided bounds for the
  leading Gram coefficient of `X^k`.
-/

public section

namespace Cslib.DiscreteChebyshev

open Polynomial Finset
open scoped BigOperators

/-! ### Normalized Discrete Chebyshev (Gram) Basis on `dinSet n` -/

/-- The discrete inner product `(p, q) = (1 / n) ∑_{i : Fin n} p(dinPoint n i) q(dinPoint n i)`. -/
noncomputable def gramInner (n : ℕ) (p q : ℝ[X]) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, p.eval (dinPoint n i) * q.eval (dinPoint n i)

theorem gramInner_def (n : ℕ) (p q : ℝ[X]) :
    gramInner n p q =
      (1 / (n : ℝ)) * ∑ i : Fin n, p.eval (dinPoint n i) * q.eval (dinPoint n i) := by
  simp [gramInner]

theorem gramInner_zero_left (n : ℕ) (q : ℝ[X]) : gramInner n 0 q = 0 := by
  simp [gramInner]

theorem gramInner_symm (n : ℕ) (p q : ℝ[X]) : gramInner n p q = gramInner n q p := by
  simp only [gramInner, mul_comm (p.eval _)]

theorem gramInner_add_left (n : ℕ) (p₁ p₂ q : ℝ[X]) :
    gramInner n (p₁ + p₂) q = gramInner n p₁ q + gramInner n p₂ q := by
  simp only [gramInner, eval_add, add_mul, Finset.sum_add_distrib, mul_add]

theorem gramInner_smul_left (n : ℕ) (c : ℝ) (p q : ℝ[X]) :
    gramInner n (C c * p) q = c * gramInner n p q := by
  simp only [gramInner, eval_mul, eval_C]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Normalization constant `‖R_d‖` for the `d`-th discrete Rodrigues polynomial. -/
noncomputable def gramNormFactor (n d : ℕ) : ℝ :=
  Real.sqrt (((n + d).factorial : ℝ) /
    ((2 * d + 1 : ℝ) * (n : ℝ) * ((n - d - 1).factorial : ℝ) * (d.factorial : ℝ) ^ 2))

private theorem sq_gramNormFactor (n d : ℕ) :
    (gramNormFactor n d) ^ 2 =
      ((n + d).factorial : ℝ) /
        ((2 * d + 1 : ℝ) * (n : ℝ) * ((n - d - 1).factorial : ℝ) * (d.factorial : ℝ) ^ 2) := by
  rw [gramNormFactor, Real.sq_sqrt (by positivity)]

theorem gramNormFactor_pos {n d : ℕ} (hn : 1 ≤ n) (_hd : d < n) : 0 < gramNormFactor n d := by
  unfold gramNormFactor
  refine Real.sqrt_pos.2 ?_
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  positivity

/-- The `d`-th orthonormal discrete Chebyshev (Gram) polynomial `φ_d` for grid parameter `n`. -/
noncomputable def gramPoly (n d : ℕ) : ℝ[X] :=
  C (gramNormFactor n d)⁻¹ *
    (rodriguesJ n d).comp (C ((n : ℝ) / 2) * X + C (((n : ℝ) - 1) / 2))

theorem gramPoly_eval_dinPoint {n d : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (gramPoly n d).eval (dinPoint n i) =
      (gramNormFactor n d)⁻¹ * (rodriguesJ n d).eval (i : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [gramPoly, eval_mul, eval_C, eval_comp]
  simp only [eval_add, eval_mul, eval_C, eval_X, dinPoint_def]
  have harg : (n : ℝ) / 2 * (-1 + (2 * (i : ℝ) + 1) / (n : ℝ)) + ((n : ℝ) - 1) / 2 = (i : ℝ) := by
    field_simp
    ring
  rw [harg]

/-- Orthonormality of the discrete Chebyshev polynomials: `(φ_i, φ_j) = δ_{ij}` for `i, j < n`. -/
theorem gramInner_gramPoly {n i j : ℕ} (hn : 1 ≤ n) (hi : i < n) (hj : j < n) :
    gramInner n (gramPoly n i) (gramPoly n j) = if i = j then 1 else 0 := by
  have hsum_eq (d₁ d₂ : ℕ) :
      ∑ k : Fin n, (rodriguesJ n d₁).eval (k : ℝ) * (rodriguesJ n d₂).eval (k : ℝ) =
        ∑ k ∈ range n, (rodriguesJ n d₁).eval (k : ℝ) * (rodriguesJ n d₂).eval (k : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range
      (fun k ↦ (rodriguesJ n d₁).eval (k : ℝ) * (rodriguesJ n d₂).eval (k : ℝ))]
  have hlt_zero {a b : ℕ} (hab : a < b) (hb : b < n) :
      gramInner n (gramPoly n a) (gramPoly n b) = 0 := by
    simp only [gramInner]
    have heval : ∑ k : Fin n,
          (gramPoly n a).eval (dinPoint n k) * (gramPoly n b).eval (dinPoint n k) =
        (gramNormFactor n a)⁻¹ * (gramNormFactor n b)⁻¹ *
          ∑ k ∈ range n, (rodriguesJ n a).eval (k : ℝ) * (rodriguesJ n b).eval (k : ℝ) := by
      rw [← hsum_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [gramPoly_eval_dinPoint hn k, gramPoly_eval_dinPoint hn k]
      ring
    rw [heval]
    have hdeg_lt : (rodriguesJ n a).natDegree < b := by
      rw [(rodriguesJ_natDegree_and_leadingCoeff n a).1]
      exact hab
    rw [sum_eval_mul_rodriguesJ_eq_zero hn hdeg_lt]
    simp
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hij.ne), hlt_zero hij hj]
  · simp only [↓reduceIte, gramInner]
    have heval : ∑ k : Fin n,
          (gramPoly n i).eval (dinPoint n k) * (gramPoly n i).eval (dinPoint n k) =
        ((gramNormFactor n i)⁻¹) ^ 2 *
          ∑ k ∈ range n, ((rodriguesJ n i).eval (k : ℝ)) ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ((rodriguesJ n i).eval (k : ℝ)) ^ 2), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [gramPoly_eval_dinPoint hn k]
      ring
    rw [heval, sum_rodriguesJ_sq hn hi]
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hpos : 0 < gramNormFactor n i := gramNormFactor_pos hn hi
    rw [inv_pow, sq_gramNormFactor]
    have hnum_ne : ((n + i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hden1 : (2 * (i : ℝ) + 1) ≠ 0 := by positivity
    have hden2 : ((n - i - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hden3 : (i.factorial : ℝ) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
    field_simp
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hij.ne'), gramInner_symm, hlt_zero hij hi]

theorem gramPoly_natDegree_and_leadingCoeff {n d : ℕ} (hn : 1 ≤ n) (hd : d < n) :
    (gramPoly n d).natDegree = d ∧
      (gramPoly n d).leadingCoeff =
        (gramNormFactor n d)⁻¹ * ((2 * d).factorial : ℝ) / ((d.factorial : ℝ) ^ 3) *
          ((n : ℝ) / 2) ^ d := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hlin_deg : (C ((n : ℝ) / 2) * X + C (((n : ℝ) - 1) / 2)).natDegree = 1 :=
    natDegree_linear (by positivity)
  have hlin_lead : (C ((n : ℝ) / 2) * X + C (((n : ℝ) - 1) / 2)).leadingCoeff = (n : ℝ) / 2 :=
    leadingCoeff_linear (by positivity)
  obtain ⟨hdegR, hleadR⟩ := rodriguesJ_natDegree_and_leadingCoeff n d
  have hcomp_deg :
      ((rodriguesJ n d).comp (C ((n : ℝ) / 2) * X + C (((n : ℝ) - 1) / 2))).natDegree = d := by
    rw [natDegree_comp, hdegR, hlin_deg, mul_one]
  have hcomp_lead :
      ((rodriguesJ n d).comp (C ((n : ℝ) / 2) * X + C (((n : ℝ) - 1) / 2))).leadingCoeff =
        ((2 * d).factorial : ℝ) / ((d.factorial : ℝ) ^ 3) * ((n : ℝ) / 2) ^ d := by
    rw [leadingCoeff_comp (by rw [hlin_deg]; exact one_ne_zero), hdegR, hleadR, hlin_lead]
  have hnorm_ne : (gramNormFactor n d)⁻¹ ≠ 0 := inv_ne_zero (gramNormFactor_pos hn hd).ne'
  refine ⟨?_, ?_⟩
  · rw [gramPoly, natDegree_C_mul hnorm_ne, hcomp_deg]
  · rw [gramPoly, leadingCoeff_mul, leadingCoeff_C, hcomp_lead]
    ring

theorem gramPoly_zero (n : ℕ) (hn : 1 ≤ n) : gramPoly n 0 = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hrod0 : rodriguesJ n 0 = 1 := rodriguesJ_zero n
  have hnorm0 : gramNormFactor n 0 = 1 := by
    unfold gramNormFactor
    have hfac : ((n - 0 - 1).factorial : ℝ) * (n : ℝ) = (n.factorial : ℝ) := by
      have : n - 0 - 1 + 1 = n := by omega
      conv_rhs => rw [← this, Nat.factorial_succ, Nat.cast_mul, this]
      ring
    simp only [Nat.add_zero, Nat.cast_zero, mul_zero, zero_add, one_mul, Nat.factorial_zero,
      Nat.cast_one, one_pow, mul_one]
    rw [← hfac]
    field_simp
    simp
  simp [gramPoly, hrod0, hnorm0]

/-! ### Three-Term Recurrence Coefficients -/

/-- The discrete Chebyshev three-term recurrence coefficient
`α_i = (n / (i + 1)) √(((i + 1)^2 - 1/4) / (n^2 - (i + 1)^2))`. -/
noncomputable def gramAlpha (n i : ℕ) : ℝ :=
  ((n : ℝ) / ((i + 1 : ℕ) : ℝ)) *
    Real.sqrt ((((i + 1 : ℕ) : ℝ) ^ 2 - 1 / 4) / ((n : ℝ) ^ 2 - ((i + 1 : ℕ) : ℝ) ^ 2))

theorem gramAlpha_pos {n i : ℕ} (hi : i + 1 < n) : 0 < gramAlpha n i := by
  unfold gramAlpha
  have hd : (1 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le i)
  have hnum : 0 < ((i + 1 : ℕ) : ℝ) ^ 2 - 1 / 4 := by nlinarith
  have hden : 0 < (n : ℝ) ^ 2 - ((i + 1 : ℕ) : ℝ) ^ 2 := by
    have hlt : ((i + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hi
    nlinarith
  have hn0 : (0 : ℝ) < n := by
    have : (0 : ℕ) < n := by omega
    exact_mod_cast this
  positivity

/-- Ratio of consecutive leading coefficients of `gramPoly` equals `2 * gramAlpha n d`. -/
theorem leadingCoeff_gramPoly_succ_div {n d : ℕ} (hn : 1 ≤ n) (hd : d + 1 < n) :
    (gramPoly n (d + 1)).leadingCoeff = 2 * gramAlpha n d * (gramPoly n d).leadingCoeff := by
  obtain ⟨_, hl0⟩ := gramPoly_natDegree_and_leadingCoeff hn (Nat.lt_of_succ_lt hd)
  obtain ⟨_, hl1⟩ := gramPoly_natDegree_and_leadingCoeff hn hd
  rw [hl0, hl1]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h2d : ((2 * (d + 1)).factorial : ℝ) =
      (2 * (d + 1 : ℝ)) * (2 * (d : ℝ) + 1) * ((2 * d).factorial : ℝ) := by
    rw [show 2 * (d + 1) = (2 * d + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_mul]
    push_cast
    ring
  have hd1_fac : ((d + 1).factorial : ℝ) = (d + 1 : ℝ) * (d.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  have hnd_fac : ((n + (d + 1)).factorial : ℝ) = (n + d + 1 : ℝ) * ((n + d).factorial : ℝ) := by
    rw [show n + (d + 1) = (n + d) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring
  have hnd_sub : ((n - d - 1).factorial : ℝ) =
    (n - d - 1 : ℝ) * ((n - (d + 1) - 1).factorial : ℝ) := by
    rw [show n - d - 1 = (n - (d + 1) - 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
      show n - (d + 1) - 1 + 1 = n - d - 1 by omega]
    rw [Nat.cast_sub (by omega : 1 ≤ n - d), Nat.cast_sub (by omega : d ≤ n)]
    push_cast
    ring
  have hnorm_ratio : gramNormFactor n d / gramNormFactor n (d + 1) =
      (d + 1 : ℝ) * Real.sqrt ((2 * (d : ℝ) + 3) / ((2 * (d : ℝ) + 1) * ((n + d +
        1 : ℝ) * (n - d - 1 : ℝ)))) := by
    have hpos0 := gramNormFactor_pos hn (Nat.lt_of_succ_lt hd)
    have hpos1 := gramNormFactor_pos hn hd
    have hsq : (gramNormFactor n d / gramNormFactor n (d + 1)) ^ 2 =
        ((d + 1 : ℝ) * Real.sqrt ((2 * (d : ℝ) + 3) /
          ((2 * (d : ℝ) + 1) * ((n + d + 1 : ℝ) * (n - d - 1 : ℝ))))) ^ 2 := by
      have h1sq : (gramNormFactor n (d + 1)) ^ 2 =
          ((n + (d + 1)).factorial : ℝ) /
            ((2 * (d + 1 : ℝ) + 1) * (n : ℝ) * ((n - (d + 1) - 1).factorial : ℝ) *
              ((d + 1).factorial : ℝ) ^ 2) := by
        simpa [Nat.cast_add, Nat.cast_one] using sq_gramNormFactor n (d + 1)
      rw [div_pow, sq_gramNormFactor n d, h1sq, mul_pow, Real.sq_sqrt (by
        have : (0 : ℝ) < n - d - 1 := by
          have : d + 1 < n := hd
          have : (d + 1 : ℝ) < n := by exact_mod_cast this
          linarith
        positivity)]
      rw [hnd_fac, hnd_sub, hd1_fac]
      have hne1 : ((n + d).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hne2 : ((n - (d + 1) - 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hne3 : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hne4 : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
      have hne5 : (n + d + 1 : ℝ) ≠ 0 := by positivity
      have hne6 : (n - d - 1 : ℝ) ≠ 0 := by
        have : (d + 1 : ℝ) < n := by exact_mod_cast hd
        linarith
      have hne7 : (d + 1 : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    have hrhs_nonneg : 0 ≤ (d + 1 : ℝ) * Real.sqrt ((2 * (d : ℝ) + 3) /
        ((2 * (d : ℝ) + 1) * ((n + d + 1 : ℝ) * (n - d - 1 : ℝ)))) := by positivity
    exact (sq_eq_sq₀ (div_nonneg hpos0.le hpos1.le) hrhs_nonneg).1 hsq
  have halph : 2 * gramAlpha n d =
      ((n : ℝ) / (d + 1 : ℝ)) *
        Real.sqrt ((2 * (d : ℝ) + 1) * (2 * (d : ℝ) + 3) / ((n + d +
          1 : ℝ) * (n - d - 1 : ℝ))) := by
    unfold gramAlpha
    have heq1 : (((d + 1 : ℕ) : ℝ) ^ 2 - 1 / 4) = (2 * (d : ℝ) + 1) * (2 * (d : ℝ) + 3) / 4 := by
      push_cast; ring
    have heq2 : ((n : ℝ) ^ 2 - ((d + 1 : ℕ) : ℝ) ^ 2) = (n + d + 1 : ℝ) * (n - d - 1 : ℝ) := by
      push_cast; ring
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [heq1, heq2, show ((2 * (d : ℝ) + 1) * (2 * (d : ℝ) + 3) / 4) /
        ((n + d + 1 : ℝ) * (n - d - 1 : ℝ)) =
        ((2 * (d : ℝ) + 1) * (2 * (d : ℝ) + 3) / ((n + d + 1 : ℝ) * (n - d - 1 : ℝ))) / 4 by ring,
      Real.sqrt_div (by
        have : (d + 1 : ℝ) < n := by exact_mod_cast hd
        have : 0 < (n + d + 1 : ℝ) * (n - d - 1 : ℝ) := by
          apply mul_pos <;> linarith
        positivity),
      h4]
    push_cast
    ring
  rw [halph]
  have h1 : (gramNormFactor n (d + 1))⁻¹ =
      (gramNormFactor n d)⁻¹ * (gramNormFactor n d / gramNormFactor n (d + 1)) := by
    have hne := (gramNormFactor_pos hn (Nat.lt_of_succ_lt hd)).ne'
    field_simp
  rw [h1, hnorm_ratio, h2d, hd1_fac, pow_succ]
  have hsqrt_comb :
      Real.sqrt ((2 * (d : ℝ) + 3) / ((2 * (d : ℝ) + 1) * ((n + d + 1 : ℝ) * (n - d - 1 : ℝ)))) *
        (2 * (d : ℝ) + 1) =
      Real.sqrt ((2 * (d : ℝ) + 1) * (2 * (d : ℝ) + 3) / ((n + d + 1 : ℝ) * (n - d - 1 : ℝ))) := by
    have hnd : 0 < (n + d + 1 : ℝ) * (n - d - 1 : ℝ) := by
      have : (d + 1 : ℝ) < n := by exact_mod_cast hd
      apply mul_pos <;> linarith
    have h2d1_pos : 0 < 2 * (d : ℝ) + 1 := by positivity
    conv_lhs =>
      arg 2
      rw [← Real.sqrt_sq h2d1_pos.le]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have hne_d : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hne_d1 : (d + 1 : ℝ) ≠ 0 := by positivity
  calc (gramNormFactor n d)⁻¹ * ((d + 1 : ℝ) *
          Real.sqrt ((2 * (d : ℝ) + 3) / ((2 * (d : ℝ) + 1) * ((n + d +
            1 : ℝ) * (n - d - 1 : ℝ))))) *
        ((2 * (d + 1 : ℝ)) * (2 * (d : ℝ) + 1) * ((2 * d).factorial : ℝ)) /
        ((d + 1 : ℝ) * (d.factorial : ℝ)) ^ 3 * (((n : ℝ) / 2) ^ d * ((n : ℝ) / 2))
      = (gramNormFactor n d)⁻¹ * ((2 * d).factorial : ℝ) / (d.factorial : ℝ) ^ 3 *
          ((n : ℝ) / 2) ^ d * ((n : ℝ) / (d + 1 : ℝ)) *
          (Real.sqrt ((2 * (d : ℝ) + 3) / ((2 * (d : ℝ) + 1) * ((n + d +
            1 : ℝ) * (n - d - 1 : ℝ)))) *
            (2 * (d : ℝ) + 1)) := by
        field_simp
    _ = ((n : ℝ) / (d + 1 : ℝ)) *
          Real.sqrt ((2 * (d : ℝ) + 1) * (2 * (d : ℝ) + 3) / ((n + d + 1 : ℝ) * (n - d - 1 : ℝ))) *
        ((gramNormFactor n d)⁻¹ * ((2 * d).factorial : ℝ) / (d.factorial : ℝ) ^ 3 *
          ((n : ℝ) / 2) ^ d) := by
        rw [hsqrt_comb]
        ring

/-- Discrete Chebyshev expansion coefficient `gramInner n p (gramPoly n d)`. -/
noncomputable def gramCoeff (n d : ℕ) (p : ℝ[X]) : ℝ :=
  gramInner n p (gramPoly n d)

theorem gramCoeff_def (n d : ℕ) (p : ℝ[X]) :
    gramCoeff n d p = gramInner n p (gramPoly n d) := by
  simp [gramCoeff]

private theorem gramInner_sum_left {ι : Type*} (n : ℕ) (s : Finset ι)
    (f : ι → ℝ[X]) (q : ℝ[X]) :
    gramInner n (∑ i ∈ s, f i) q = ∑ i ∈ s, gramInner n (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gramInner]
  | insert i s his ih =>
    rw [Finset.sum_insert his, Finset.sum_insert his, gramInner_add_left, ih]

private theorem gramInner_sum_right {ι : Type*} (n : ℕ) (p : ℝ[X]) (s : Finset ι)
    (f : ι → ℝ[X]) :
    gramInner n p (∑ i ∈ s, f i) = ∑ i ∈ s, gramInner n p (f i) := by
  rw [gramInner_symm, gramInner_sum_left]
  exact Finset.sum_congr rfl fun i _ ↦ gramInner_symm n (f i) p

private theorem gramCoeff_sum_range_eq_zero {n m k : ℕ} (hn : 1 ≤ n) (hm : m < n) (hkm : k ≤ m)
    (c : ℕ → ℝ) :
    gramCoeff n m (∑ d ∈ range k, C (c d) * gramPoly n d) = 0 := by
  rw [gramCoeff, gramInner_sum_left]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  have hdm : d < m := lt_of_lt_of_le (Finset.mem_range.1 hd) hkm
  rw [gramInner_smul_left, gramInner_gramPoly hn (hdm.trans hm) hm,
    ite_eq_right_iff.2 (fun h ↦ absurd h hdm.ne), mul_zero]

/-- Unique expansion of any polynomial of degree `≤ k < n` in
`{gramPoly n 0, ..., gramPoly n k}`. -/
theorem eq_sum_gramCoeff {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) {p : ℝ[X]} (hp : p.natDegree ≤ k) :
    p = ∑ d ∈ range (k + 1), C (gramCoeff n d p) * gramPoly n d := by
  induction k generalizing p with
  | zero =>
    obtain ⟨a, rfl⟩ := natDegree_eq_zero.1 (Nat.le_zero.1 hp)
    rw [Finset.sum_range_one, gramCoeff, gramInner, gramPoly_zero n hn, mul_one]
    have hsum : ∑ i : Fin n, (C a).eval (dinPoint n i) * (1 : ℝ[X]).eval (dinPoint n i) =
      n * a := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [hsum]
    congr 1
    field_simp
  | succ k ih =>
    by_cases hpdeg : p.natDegree ≤ k
    · have hih := ih (Nat.lt_of_succ_lt hk) hpdeg
      have horth : gramCoeff n (k + 1) p = 0 := by
        rw [hih]
        exact gramCoeff_sum_range_eq_zero hn hk le_rfl _
      rw [Finset.sum_range_succ, horth, map_zero, zero_mul, add_zero]
      exact hih
    · have hp_eq : p.natDegree = k + 1 := by omega
      have hlead_ne : (gramPoly n (k + 1)).leadingCoeff ≠ 0 := by
        obtain ⟨hdeg, -⟩ := gramPoly_natDegree_and_leadingCoeff hn hk
        intro h0
        have := leadingCoeff_eq_zero.1 h0
        rw [this, natDegree_zero] at hdeg
        omega
      let c := p.leadingCoeff / (gramPoly n (k + 1)).leadingCoeff
      let q := p - C c * gramPoly n (k + 1)
      have hq_deg : q.natDegree ≤ k := by
        obtain ⟨hdeg, -⟩ := gramPoly_natDegree_and_leadingCoeff hn hk
        have hcm_deg : (C c * gramPoly n (k + 1)).natDegree ≤ k + 1 :=
          (natDegree_C_mul_le _ _).trans hdeg.le
        have htop : q.coeff (k + 1) = 0 := by
          simp only [q, coeff_sub, coeff_C_mul]
          have hp_lead : p.coeff (k + 1) = p.leadingCoeff := by
            conv_lhs => rw [← hp_eq]
            exact coeff_natDegree
          have hg_lead : (gramPoly n (k + 1)).coeff (k + 1) =
              (gramPoly n (k + 1)).leadingCoeff := by
            conv_lhs => arg 2; rw [← hdeg]
            exact coeff_natDegree
          rw [hp_lead, hg_lead]
          dsimp [c]
          field_simp
          ring
        have hle : q.natDegree ≤ k + 1 := by simpa using natDegree_sub_le_of_le hp hcm_deg
        by_contra! hgt
        have hqeq : q.natDegree = k + 1 := by omega
        have hne : q.coeff (k + 1) ≠ 0 := by
          rw [← hqeq, ← leadingCoeff]
          exact leadingCoeff_ne_zero.2 (by intro h0; simp [h0] at hqeq)
        exact hne htop
      have hih := ih (Nat.lt_of_succ_lt hk) hq_deg
      have hpc : gramCoeff n (k + 1) p = c := by
        have hpq : p = q + C c * gramPoly n (k + 1) := by dsimp [q]; ring
        have hq0 : gramCoeff n (k + 1) q = 0 := by
          rw [hih]
          exact gramCoeff_sum_range_eq_zero hn hk le_rfl _
        rw [gramCoeff, hpq, gramInner_add_left, gramInner_smul_left,
          gramInner_gramPoly hn hk hk, ite_eq_left_iff.2 (fun h ↦ absurd rfl h), mul_one]
        change gramCoeff n (k + 1) q + c = c
        rw [hq0, zero_add]
      have hd_eq (d : ℕ) (hd : d ∈ range (k + 1)) : gramCoeff n d p = gramCoeff n d q := by
        have hpq : p = q + C c * gramPoly n (k + 1) := by dsimp [q]; ring
        have hdk : d < k + 1 := Finset.mem_range.1 hd
        rw [gramCoeff, hpq, gramInner_add_left, gramInner_smul_left,
          gramInner_gramPoly hn hk (hdk.trans hk), ite_eq_right_iff.2 (fun h ↦ absurd h hdk.ne'),
          mul_zero, add_zero]
        rfl
      rw [Finset.sum_range_succ, hpc]
      have hsum_eq : ∑ d ∈ range (k + 1), C (gramCoeff n d p) * gramPoly n d =
          ∑ d ∈ range (k + 1), C (gramCoeff n d q) * gramPoly n d :=
        Finset.sum_congr rfl fun d hd ↦ by rw [hd_eq d hd]
      rw [hsum_eq, ← hih]
      dsimp [q]
      ring

/-- Top Gram coefficient of a polynomial of degree `k < n`. -/
theorem gramCoeff_eq_leadingCoeff_div {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) {p : ℝ[X]}
    (hp : p.natDegree = k) :
    gramCoeff n k p = p.leadingCoeff / (gramPoly n k).leadingCoeff := by
  have hexp := eq_sum_gramCoeff hn hk hp.le
  rw [Finset.sum_range_succ] at hexp
  set s := ∑ d ∈ range k, C (gramCoeff n d p) * gramPoly n d
  have hs_deg : s.natDegree < k ∨ k = 0 := by
    rcases k with _ | k
    · exact Or.inr rfl
    · left
      have hle : s.natDegree ≤ k := by
        refine natDegree_sum_le_of_forall_le _ _ fun d hd ↦ ?_
        have hdk : d ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)
        exact (natDegree_C_mul_le _ _).trans
          ((gramPoly_natDegree_and_leadingCoeff hn (by omega)).1.le.trans hdk)
      omega
  have hg_deg := (gramPoly_natDegree_and_leadingCoeff hn hk).1
  have hcoeff : p.coeff k = gramCoeff n k p * (gramPoly n k).leadingCoeff := by
    conv_lhs => rw [hexp]
    rw [coeff_add, coeff_C_mul]
    have hgk : (gramPoly n k).coeff k = (gramPoly n k).leadingCoeff := by
      conv_lhs => arg 2; rw [← hg_deg]
      exact coeff_natDegree
    rw [hgk]
    rcases hs_deg with hlt | rfl
    · rw [coeff_eq_zero_of_natDegree_lt hlt, zero_add]
    · simp [s]
  have hp_lead : p.coeff k = p.leadingCoeff := by
    conv_lhs => rw [← hp]
    exact coeff_natDegree
  rw [hp_lead] at hcoeff
  have hne : (gramPoly n k).leadingCoeff ≠ 0 := by
    obtain ⟨hdeg, _⟩ := gramPoly_natDegree_and_leadingCoeff hn hk
    intro h0
    have := leadingCoeff_eq_zero.1 h0
    rw [this, natDegree_zero] at hdeg
    by_cases hk0 : k = 0
    · subst hk0; rw [gramPoly_zero n hn] at h0; simp at h0
    · exact hk0 hdeg.symm
  exact eq_div_of_mul_eq hne hcoeff.symm

/-- Negating `x` reverses `dinPoint n i` via `i ↦ n - 1 - i`. -/
theorem dinPoint_rev {n : ℕ} (i : Fin n) :
    dinPoint n ⟨n - 1 - i.val, by omega⟩ = -dinPoint n i := by
  rw [dinPoint_def, dinPoint_def]
  have hi : i.val < n := i.isLt
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  have hn0 : (n : ℝ) ≠ 0 := by
    have : 0 < n := by omega
    exact Nat.cast_ne_zero.2 this.ne'
  field_simp
  ring

private theorem gramPoly_eval_neg_dinPoint {n d : ℕ} (hn : 1 ≤ n) (hd : d < n) (i : Fin n) :
    (gramPoly n d).eval (-dinPoint n i) = (-1 : ℝ) ^ d * (gramPoly n d).eval (dinPoint n i) := by
  let q : ℝ[X] := (gramPoly n d).comp (-X)
  have hq_deg : q.natDegree = d := by
    dsimp [q]
    rw [natDegree_comp, (gramPoly_natDegree_and_leadingCoeff hn hd).1,
      natDegree_neg, natDegree_X, mul_one]
  have hq_exp := eq_sum_gramCoeff hn hd hq_deg.le
  have hcoeff_lt (e : ℕ) (he : e < d) : gramCoeff n e q = 0 := by
    simp only [gramCoeff, gramInner, q, eval_comp, eval_neg, eval_X]
    let rev : Fin n ≃ Fin n :=
      { toFun := fun i ↦ ⟨n - 1 - i.val, by omega⟩
        invFun := fun i ↦ ⟨n - 1 - i.val, by omega⟩
        left_inv := fun i ↦ Fin.ext (by dsimp; omega)
        right_inv := fun i ↦ Fin.ext (by dsimp; omega) }
    have hsum_rev :
        ∑ k : Fin n, (gramPoly n d).eval (-dinPoint n k) * (gramPoly n e).eval (dinPoint n k) =
          ∑ k : Fin n,
            (gramPoly n d).eval (dinPoint n k) * (gramPoly n e).eval (-dinPoint n k) := by
      refine Fintype.sum_equiv rev _ _ fun k ↦ ?_
      simp only [rev, Equiv.coe_fn_mk]
      rw [dinPoint_rev k, neg_neg]
    rw [hsum_rev]
    have he_deg : ((gramPoly n e).comp (-X)).natDegree = e := by
      rw [natDegree_comp, (gramPoly_natDegree_and_leadingCoeff hn (he.trans hd)).1,
        natDegree_neg, natDegree_X, mul_one]
    have he_exp := eq_sum_gramCoeff hn (he.trans hd) he_deg.le
    have hinner_orth : gramInner n (gramPoly n d) ((gramPoly n e).comp (-X)) = 0 := by
      rw [he_exp, gramInner_symm]
      exact gramCoeff_sum_range_eq_zero hn hd (by omega) _
    simpa [gramInner] using hinner_orth
  have hq_eq : q = C (gramCoeff n d q) * gramPoly n d := by
    conv_lhs => rw [hq_exp, Finset.sum_range_succ]
    have hz : ∑ e ∈ range d, C (gramCoeff n e q) * gramPoly n e = 0 :=
      Finset.sum_eq_zero fun e he ↦ by rw [hcoeff_lt e (Finset.mem_range.1 he), map_zero, zero_mul]
    rw [hz, zero_add]
  have hq_lead : q.leadingCoeff = (-1 : ℝ) ^ d * (gramPoly n d).leadingCoeff := by
    dsimp [q]
    rw [comp_neg_X_leadingCoeff_eq, (gramPoly_natDegree_and_leadingCoeff hn hd).1]
  have hc : gramCoeff n d q = (-1 : ℝ) ^ d := by
    rw [gramCoeff_eq_leadingCoeff_div hn hd hq_deg, hq_lead]
    have hne : (gramPoly n d).leadingCoeff ≠ 0 := by
      obtain ⟨hdeg, -⟩ := gramPoly_natDegree_and_leadingCoeff hn hd
      intro h0
      have := leadingCoeff_eq_zero.1 h0
      rw [this, natDegree_zero] at hdeg
      by_cases hd0 : d = 0
      · subst hd0; rw [gramPoly_zero n hn] at h0; simp at h0
      · exact hd0 hdeg.symm
    field_simp
  have hev := congrArg (fun p : ℝ[X] ↦ p.eval (dinPoint n i)) hq_eq
  simpa [q, hc] using hev

/-- Three-term recurrence for discrete Chebyshev polynomials:
`φ_{d+1}(x) = 2 α_d x φ_d(x) - (α_d / α_{d-1}) φ_{d-1}(x)`. -/
theorem gramPoly_recurrence {n d : ℕ} (hn : 1 ≤ n) (hd : d + 1 < n) :
    gramPoly n (d + 1) =
      if d = 0 then C (2 * gramAlpha n 0) * X * gramPoly n 0
      else C (2 * gramAlpha n d) * X * gramPoly n d -
        C (gramAlpha n d / gramAlpha n (d - 1)) * gramPoly n (d - 1) := by
  let p : ℝ[X] := gramPoly n (d + 1) - C (2 * gramAlpha n d) * X * gramPoly n d
  have hp_deg : p.natDegree ≤ d := by
    obtain ⟨hdeg1, _⟩ := gramPoly_natDegree_and_leadingCoeff hn hd
    obtain ⟨hdeg0, _⟩ := gramPoly_natDegree_and_leadingCoeff hn (Nat.lt_of_succ_lt hd)
    have hmul_deg : (C (2 * gramAlpha n d) * X * gramPoly n d).natDegree ≤ d + 1 := by
      refine (natDegree_mul_le).trans ?_
      have h1 : (C (2 * gramAlpha n d) * X).natDegree ≤ 1 :=
        (natDegree_C_mul_le _ _).trans natDegree_X_le
      omega
    have hle : p.natDegree ≤ d + 1 :=
      (natDegree_sub_le_of_le hdeg1.le hmul_deg).trans_eq (max_self _)
    have htop : p.coeff (d + 1) = 0 := by
      simp only [p, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul]
      have h1 : (gramPoly n (d + 1)).coeff (d + 1) = (gramPoly n (d + 1)).leadingCoeff := by
        conv_lhs => arg 2; rw [← hdeg1]
        exact coeff_natDegree
      have h0 : (gramPoly n d).coeff d = (gramPoly n d).leadingCoeff := by
        conv_lhs => arg 2; rw [← hdeg0]
        exact coeff_natDegree
      rw [h1, h0, leadingCoeff_gramPoly_succ_div hn hd]
      ring
    by_contra! hgt
    have hpeq : p.natDegree = d + 1 := by omega
    have hne : p.coeff (d + 1) ≠ 0 := by
      rw [← hpeq, ← leadingCoeff]
      exact leadingCoeff_ne_zero.2 (by intro h0; simp [h0] at hpeq)
    exact hne htop
  have hp_exp := eq_sum_gramCoeff hn (Nat.lt_of_succ_lt hd) hp_deg
  have hcoeff_lt (e : ℕ) (he : e + 1 < d) : gramCoeff n e p = 0 := by
    have hed : e < d := by omega
    have he1 : e + 1 < n := by omega
    simp only [gramCoeff, p]
    rw [show gramPoly n (d + 1) - C (2 * gramAlpha n d) * X * gramPoly n d =
        gramPoly n (d + 1) + C (-2 * gramAlpha n d) * (X * gramPoly n d) by
          simp only [map_neg, map_mul]; ring,
      gramInner_add_left, gramInner_smul_left,
      gramInner_gramPoly hn hd (hed.trans (Nat.lt_of_succ_lt hd)),
      ite_eq_right_iff.2 (fun h ↦ absurd h (by omega)), zero_add]
    have hswap : gramInner n (X * gramPoly n d) (gramPoly n e) =
        gramInner n (gramPoly n d) (X * gramPoly n e) := by
      simp only [gramInner, eval_mul, eval_X]
      refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)
    have hxe_deg : (X * gramPoly n e).natDegree ≤ e + 1 := by
      have hle : (X * gramPoly n e).natDegree ≤ X.natDegree + (gramPoly n e).natDegree :=
        natDegree_mul_le
      rw [natDegree_X,
        (gramPoly_natDegree_and_leadingCoeff hn (hed.trans (Nat.lt_of_succ_lt hd))).1]
        at hle
      omega
    have hxe_exp := eq_sum_gramCoeff hn he1 hxe_deg
    have horth : gramInner n (gramPoly n d) (X * gramPoly n e) = 0 := by
      rw [hxe_exp, gramInner_symm]
      exact gramCoeff_sum_range_eq_zero hn (Nat.lt_of_succ_lt hd) (by omega) _
    rw [hswap, horth, mul_zero]
  have hcoeff_d : gramCoeff n d p = 0 := by
    simp only [gramCoeff, p]
    rw [show gramPoly n (d + 1) - C (2 * gramAlpha n d) * X * gramPoly n d =
        gramPoly n (d + 1) + C (-2 * gramAlpha n d) * (X * gramPoly n d) by
          simp only [map_neg, map_mul]; ring,
      gramInner_add_left, gramInner_smul_left,
      gramInner_gramPoly hn hd (Nat.lt_of_succ_lt hd),
      ite_eq_right_iff.2 (fun h ↦ absurd h (by omega)), zero_add]
    have hodd : gramInner n (X * gramPoly n d) (gramPoly n d) = 0 := by
      simp only [gramInner, eval_mul, eval_X]
      let rev : Fin n ≃ Fin n :=
        { toFun := fun i ↦ ⟨n - 1 - i.val, by omega⟩
          invFun := fun i ↦ ⟨n - 1 - i.val, by omega⟩
          left_inv := fun i ↦ Fin.ext (by dsimp; omega)
          right_inv := fun i ↦ Fin.ext (by dsimp; omega) }
      have hneg : ∑ i : Fin n, dinPoint n i * (gramPoly n d).eval (dinPoint n i) *
            (gramPoly n d).eval (dinPoint n i) =
          -(∑ i : Fin n, dinPoint n i * (gramPoly n d).eval (dinPoint n i) *
            (gramPoly n d).eval (dinPoint n i)) := by
        calc ∑ i : Fin n, dinPoint n i * (gramPoly n d).eval (dinPoint n i) *
              (gramPoly n d).eval (dinPoint n i)
            = ∑ i : Fin n, dinPoint n (rev i) * (gramPoly n d).eval (dinPoint n (rev i)) *
                (gramPoly n d).eval (dinPoint n (rev i)) :=
              (Fintype.sum_equiv rev _ _ fun _ ↦ rfl).symm
          _ = ∑ i : Fin n, (-dinPoint n i) *
                ((-1 : ℝ) ^ d * (gramPoly n d).eval (dinPoint n i)) *
                ((-1 : ℝ) ^ d * (gramPoly n d).eval (dinPoint n i)) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [rev, Equiv.coe_fn_mk]
              rw [dinPoint_rev i, gramPoly_eval_neg_dinPoint hn (Nat.lt_of_succ_lt hd) i]
          _ = -(∑ i : Fin n, dinPoint n i * (gramPoly n d).eval (dinPoint n i) *
                (gramPoly n d).eval (dinPoint n i)) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hsq : (-1 : ℝ) ^ d * (-1 : ℝ) ^ d = 1 := by
                rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul d)]
              calc (-dinPoint n i) * ((-1 : ℝ) ^ d * (gramPoly n d).eval (dinPoint n i)) *
                    ((-1 : ℝ) ^ d * (gramPoly n d).eval (dinPoint n i))
                  = -(dinPoint n i * (gramPoly n d).eval (dinPoint n i) *
                      (gramPoly n d).eval (dinPoint n i)) * ((-1 : ℝ) ^ d * (-1 : ℝ) ^ d) := by
                    ring
                _ = -(dinPoint n i * (gramPoly n d).eval (dinPoint n i) *
                      (gramPoly n d).eval (dinPoint n i)) := by rw [hsq, mul_one]
      have hs0 : ∑ i : Fin n, dinPoint n i * (gramPoly n d).eval (dinPoint n i) *
            (gramPoly n d).eval (dinPoint n i) = 0 := by linarith
      rw [hs0, mul_zero]
    rw [hodd, mul_zero]
  by_cases hd0 : d = 0
  · subst hd0
    simp only [↓reduceIte]
    rw [Finset.sum_range_one, hcoeff_d, map_zero, zero_mul] at hp_exp
    have : gramPoly n 1 - C (2 * gramAlpha n 0) * X * gramPoly n 0 = 0 := hp_exp
    exact sub_eq_zero.1 this
  · simp only [hd0, ↓reduceIte]
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have hcoeff_dm1 : gramCoeff n (d - 1) p = -(gramAlpha n d / gramAlpha n (d - 1)) := by
      simp only [gramCoeff, p]
      rw [show gramPoly n (d + 1) - C (2 * gramAlpha n d) * X * gramPoly n d =
          gramPoly n (d + 1) + C (-2 * gramAlpha n d) * (X * gramPoly n d) by
            simp only [map_neg, map_mul]; ring,
        gramInner_add_left, gramInner_smul_left,
        gramInner_gramPoly hn hd (by omega),
        ite_eq_right_iff.2 (fun h ↦ absurd h (by omega)), zero_add]
      have hswap : gramInner n (X * gramPoly n d) (gramPoly n (d - 1)) =
          gramInner n (gramPoly n d) (X * gramPoly n (d - 1)) := by
        simp only [gramInner, eval_mul, eval_X]
        refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)
      have hx_deg : (X * gramPoly n (d - 1)).natDegree = d := by
        have hdm_lt : d - 1 < n := by omega
        rw [natDegree_mul X_ne_zero (by
          intro h0
          have := (gramPoly_natDegree_and_leadingCoeff hn hdm_lt).1
          rw [h0, natDegree_zero] at this
          by_cases hdm : d - 1 = 0
          · rw [hdm, gramPoly_zero n hn] at h0; simp at h0
          · exact hdm this.symm),
          natDegree_X, (gramPoly_natDegree_and_leadingCoeff hn hdm_lt).1]
        omega
      have hx_lead : (X * gramPoly n (d - 1)).leadingCoeff = (gramPoly n (d - 1)).leadingCoeff := by
        rw [leadingCoeff_mul, leadingCoeff_X, one_mul]
      have hx_exp := eq_sum_gramCoeff hn (Nat.lt_of_succ_lt hd) hx_deg.le
      have hxd_coeff : gramCoeff n d (X * gramPoly n (d - 1)) = (2 * gramAlpha n (d - 1))⁻¹ := by
        rw [gramCoeff_eq_leadingCoeff_div hn (Nat.lt_of_succ_lt hd) hx_deg, hx_lead]
        have hstep := leadingCoeff_gramPoly_succ_div hn (d := d - 1) (by omega)
        rw [show d - 1 + 1 = d by omega] at hstep
        rw [hstep]
        have halph_ne : gramAlpha n (d - 1) ≠ 0 := (gramAlpha_pos (by omega)).ne'
        have hdm_lt : d - 1 < n := by omega
        have hlead_ne : (gramPoly n (d - 1)).leadingCoeff ≠ 0 := by
          obtain ⟨hdeg, -⟩ := gramPoly_natDegree_and_leadingCoeff hn hdm_lt
          intro h0
          have := leadingCoeff_eq_zero.1 h0
          rw [this, natDegree_zero] at hdeg
          by_cases hdm : d - 1 = 0
          · rw [hdm, gramPoly_zero n hn] at h0; simp at h0
          · exact hdm hdeg.symm
        field_simp
      have hinner_eq : gramInner n (gramPoly n d) (X * gramPoly n (d - 1)) =
          (2 * gramAlpha n (d - 1))⁻¹ := by
        rw [hx_exp, gramInner_sum_right, Finset.sum_range_succ]
        have hlow : ∑ r ∈ range d,
            gramInner n (gramPoly n d)
              (C (gramCoeff n r (X * gramPoly n (d - 1))) * gramPoly n r) = 0 := by
          rw [← gramInner_sum_right, gramInner_symm]
          exact gramCoeff_sum_range_eq_zero hn (Nat.lt_of_succ_lt hd) le_rfl _
        rw [hlow, zero_add, gramInner_symm, gramInner_smul_left,
          gramInner_gramPoly hn (Nat.lt_of_succ_lt hd) (Nat.lt_of_succ_lt hd),
          ite_eq_left_iff.2 (fun h ↦ absurd rfl h), mul_one]
        exact hxd_coeff
      rw [hswap, hinner_eq]
      have halph_ne : gramAlpha n (d - 1) ≠ 0 := (gramAlpha_pos (by omega)).ne'
      field_simp
    rw [Finset.sum_range_succ, hcoeff_d, map_zero, zero_mul, add_zero,
      show d = (d - 1) + 1 by omega, Finset.sum_range_succ, hcoeff_dm1] at hp_exp
    have hlow : ∑ e ∈ range (d - 1), C (gramCoeff n e p) * gramPoly n e = 0 :=
      Finset.sum_eq_zero fun e he ↦ by
        rw [hcoeff_lt e (by have := Finset.mem_range.1 he; omega), map_zero, zero_mul]
    rw [hlow, zero_add] at hp_exp
    have hp_eq : gramPoly n (d + 1) - C (2 * gramAlpha n d) * X * gramPoly n d =
        C (-(gramAlpha n d / gramAlpha n (d - 1))) * gramPoly n (d - 1) := hp_exp
    calc gramPoly n (d + 1)
        = (gramPoly n (d + 1) - C (2 * gramAlpha n d) * X * gramPoly n d) +
            C (2 * gramAlpha n d) * X * gramPoly n d := by ring
      _ = C (-(gramAlpha n d / gramAlpha n (d - 1))) * gramPoly n (d - 1) +
            C (2 * gramAlpha n d) * X * gramPoly n d := by rw [hp_eq]
      _ = C (2 * gramAlpha n d) * X * gramPoly n d -
            C (gramAlpha n d / gramAlpha n (d - 1)) * gramPoly n (d - 1) := by
          simp only [map_neg]
          ring

/-! ### Leading Gram Coefficient of Monomials `X^k` -/

/-- Auxiliary product `∏_{i=1}^k ((i - 1/2)(i + 1/2) / i^2)`. -/
noncomputable def techProd (k : ℕ) : ℝ :=
  ∏ i ∈ range k, (((i + 1 : ℝ) - 1 / 2) * ((i + 1 : ℝ) + 1 / 2) / (i + 1 : ℝ) ^ 2)

theorem techProd_pos (k : ℕ) : 0 < techProd k := by
  unfold techProd
  refine Finset.prod_pos fun i _ ↦ ?_
  have hi : (1 : ℝ) ≤ (i + 1 : ℝ) := by exact_mod_cast Nat.succ_pos i
  have h1 : (0 : ℝ) < (i + 1 : ℝ) - 1 / 2 := by linarith
  positivity

theorem techProd_le_one (k : ℕ) : techProd k ≤ 1 := by
  induction k with
  | zero => simp [techProd]
  | succ i ih =>
    simp only [techProd, Finset.prod_range_succ] at ih ⊢
    have hi : (1 : ℝ) ≤ (i + 1 : ℝ) := by exact_mod_cast Nat.succ_pos i
    have hpos : 0 ≤ ((i + 1 : ℝ) - 1 / 2) * ((i + 1 : ℝ) + 1 / 2) / (i + 1 : ℝ) ^ 2 := by
      have h1 : (0 : ℝ) ≤ (i + 1 : ℝ) - 1 / 2 := by linarith
      positivity
    have hle : ((i + 1 : ℝ) - 1 / 2) * ((i + 1 : ℝ) + 1 / 2) / (i + 1 : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [show ((i + 1 : ℝ) - 1 / 2) * ((i + 1 : ℝ) + 1 / 2) =
        (i + 1 : ℝ) ^ 2 - 1 / 4 by ring]
    exact (mul_le_mul ih hle hpos zero_le_one).trans_eq (one_mul _)

/-- Uniform lower bound `3 / 8 ≤ techProd k` for all `k`. -/
theorem three_eighths_le_techProd (k : ℕ) : (3 : ℝ) / 8 ≤ techProd k := by
  rcases k with _ | k
  · simp [techProd]; norm_num
  · have hbound : ∀ m : ℕ, (3 : ℝ) * (m + 2 : ℝ) / (8 * (m + 1 : ℝ)) ≤ techProd (m + 1) := by
      intro m
      induction m with
      | zero =>
        simp [techProd]
        norm_num
      | succ m ih =>
        have hprod : techProd (m + 1 + 1) = techProd (m + 1) *
            (((m + 2 : ℝ) - 1 / 2) * ((m + 2 : ℝ) + 1 / 2) / (m + 2 : ℝ) ^ 2) := by
          simp only [techProd, Finset.prod_range_succ]
          push_cast
          ring_nf
        rw [hprod]
        have hstep : (((m + 2 : ℝ) ^ 2 - 1) / (m + 2 : ℝ) ^ 2) ≤
            ((m + 2 : ℝ) - 1 / 2) * ((m + 2 : ℝ) + 1 / 2) / (m + 2 : ℝ) ^ 2 := by
          rw [div_le_div_iff_of_pos_right (by positivity)]
          ring_nf
          norm_num
        have hm1 : (0 : ℝ) < m + 1 := by positivity
        have hm2 : (0 : ℝ) < m + 2 := by positivity
        have hstep_nonneg : 0 ≤ (((m + 2 : ℝ) ^ 2 - 1) / (m + 2 : ℝ) ^ 2) :=
          div_nonneg (by nlinarith) (by positivity)
        have halg : (3 : ℝ) * ((m + 1 : ℕ) + 2 : ℝ) / (8 * ((m + 1 : ℕ) + 1 : ℝ)) =
            ((3 : ℝ) * (m + 2 : ℝ) / (8 * (m + 1 : ℝ))) *
              (((m + 2 : ℝ) ^ 2 - 1) / (m + 2 : ℝ) ^ 2) := by
          push_cast
          field_simp
          ring
        rw [halg]
        exact mul_le_mul ih hstep hstep_nonneg (techProd_pos _).le
    have hmain := hbound k
    have hk1 : (0 : ℝ) < k + 1 := by positivity
    have h38 : (3 : ℝ) / 8 ≤ (3 : ℝ) * (k + 2 : ℝ) / (8 * (k + 1 : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    exact h38.trans hmain

/-- Exact product formula for `∏_{i=0}^{k-1} gramAlpha n i`. -/
theorem prod_gramAlpha {n k : ℕ} (hk : k < n) :
    ∏ i ∈ range k, gramAlpha n i =
      (n : ℝ) ^ k * Real.sqrt ((n : ℝ) / ((n - k : ℕ) : ℝ)) *
        Real.sqrt (((n - k).factorial : ℝ) / ((n + k).factorial : ℝ)) *
        Real.sqrt (techProd k) := by
  induction k with
  | zero =>
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hfac0 : (0 : ℝ) < Real.sqrt (n.factorial : ℝ) :=
      Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos n))
    simp [techProd, div_self hn0.ne', div_self hfac0.ne']
  | succ k ih =>
    have hk_lt : k < n := Nat.lt_of_succ_lt hk
    rw [Finset.prod_range_succ, ih hk_lt]
    have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    have hnk1_pos : (0 : ℝ) < ((n - (k + 1) : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hsub : ((n - k : ℕ) : ℝ) = ((n - (k + 1) : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    have hfac1 : ((n - k).factorial : ℝ) =
        ((n - k : ℕ) : ℝ) * ((n - (k + 1)).factorial : ℝ) := by
      rw [show n - k = (n - (k + 1)) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
        show n - (k + 1) + 1 = n - k by omega]
    have hfac2 : ((n + (k + 1)).factorial : ℝ) =
        ((n + k + 1 : ℝ)) * ((n + k).factorial : ℝ) := by
      rw [show n + (k + 1) = (n + k) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
      push_cast
      ring
    have htech : techProd (k + 1) = techProd k *
        ((((k + 1 : ℝ) - 1 / 2) * ((k + 1 : ℝ) + 1 / 2)) / (k + 1 : ℝ) ^ 2) := by
      simp only [techProd, Finset.prod_range_succ]
    have halpha : gramAlpha n k =
        ((n : ℝ) / (k + 1 : ℝ)) *
          Real.sqrt ((((k + 1 : ℝ) - 1 / 2) * ((k + 1 : ℝ) + 1 / 2)) /
            ((n + k + 1 : ℝ) * ((n - (k + 1) : ℕ) : ℝ))) := by
      unfold gramAlpha
      have he1 : (((k + 1 : ℕ) : ℝ) ^ 2 - 1 / 4) =
          ((k + 1 : ℝ) - 1 / 2) * ((k + 1 : ℝ) + 1 / 2) := by push_cast; ring
      have he2 : ((n : ℝ) ^ 2 - ((k + 1 : ℕ) : ℝ) ^ 2) =
          (n + k + 1 : ℝ) * ((n - (k + 1) : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [he1, he2]
      push_cast
      rfl
    rw [halpha, htech, Real.sqrt_mul (techProd_pos k).le]
    have hsqrt_comb :
        Real.sqrt ((n : ℝ) / ((n - k : ℕ) : ℝ)) *
          Real.sqrt (((n - k).factorial : ℝ) / ((n + k).factorial : ℝ)) *
          Real.sqrt ((((k + 1 : ℝ) - 1 / 2) * ((k + 1 : ℝ) + 1 / 2)) /
            ((n + k + 1 : ℝ) * ((n - (k + 1) : ℕ) : ℝ))) =
        Real.sqrt ((n : ℝ) / ((n - (k + 1) : ℕ) : ℝ)) *
          Real.sqrt (((n - (k + 1)).factorial : ℝ) / ((n + (k + 1)).factorial : ℝ)) *
          ((k + 1 : ℝ) * Real.sqrt ((((k + 1 : ℝ) - 1 / 2) * ((k + 1 : ℝ) + 1 / 2)) /
            (k + 1 : ℝ) ^ 2)) := by
      have hsq :
          (Real.sqrt ((n : ℝ) / ((n - k : ℕ) : ℝ)) *
            Real.sqrt (((n - k).factorial : ℝ) / ((n + k).factorial : ℝ)) *
            Real.sqrt ((((k + 1 : ℝ) - 1 / 2) * ((k + 1 : ℝ) + 1 / 2)) /
              ((n + k + 1 : ℝ) * ((n - (k + 1) : ℕ) : ℝ)))) ^ 2 =
          (Real.sqrt ((n : ℝ) / ((n - (k + 1) : ℕ) : ℝ)) *
            Real.sqrt (((n - (k + 1)).factorial : ℝ) / ((n + (k + 1)).factorial : ℝ)) *
            ((k + 1 : ℝ) * Real.sqrt ((((k + 1 : ℝ) - 1 / 2) * ((k + 1 : ℝ) + 1 / 2)) /
              (k + 1 : ℝ) ^ 2))) ^ 2 := by
        have hp1 : 0 ≤ (((k + 1 : ℝ) - 1 / 2) * ((k + 1 : ℝ) + 1 / 2)) /
            ((n + k + 1 : ℝ) * ((n - (k + 1) : ℕ) : ℝ)) := by
          have : (0 : ℝ) ≤ (k + 1 : ℝ) - 1 / 2 := by linarith [show (0 : ℝ) ≤ k by positivity]
          positivity
        have hp2 : 0 ≤ (((k + 1 : ℝ) - 1 / 2) * ((k + 1 : ℝ) + 1 / 2)) / (k + 1 : ℝ) ^ 2 := by
          have : (0 : ℝ) ≤ (k + 1 : ℝ) - 1 / 2 := by linarith [show (0 : ℝ) ≤ k by positivity]
          positivity
        rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
          Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt hp1,
          Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt hp2,
          hfac1, hfac2]
        have hne1 : ((n + k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        have hne2 : ((n - (k + 1)).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        have hne3 : (n + k + 1 : ℝ) ≠ 0 := by positivity
        field_simp
      exact (sq_eq_sq₀ (by positivity) (by positivity)).1 hsq
    calc (n : ℝ) ^ k * Real.sqrt ((n : ℝ) / ((n - k : ℕ) : ℝ)) *
          Real.sqrt (((n - k).factorial : ℝ) / ((n + k).factorial : ℝ)) * Real.sqrt (techProd k) *
          (((n : ℝ) / (k + 1 : ℝ)) *
            Real.sqrt ((((k + 1 : ℝ) - 1 / 2) * ((k + 1 : ℝ) + 1 / 2)) /
              ((n + k + 1 : ℝ) * ((n - (k + 1) : ℕ) : ℝ))))
        = (n : ℝ) ^ (k + 1) / (k + 1 : ℝ) * Real.sqrt (techProd k) *
            (Real.sqrt ((n : ℝ) / ((n - k : ℕ) : ℝ)) *
              Real.sqrt (((n - k).factorial : ℝ) / ((n + k).factorial : ℝ)) *
              Real.sqrt ((((k + 1 : ℝ) - 1 / 2) * ((k + 1 : ℝ) + 1 / 2)) /
                ((n + k + 1 : ℝ) * ((n - (k + 1) : ℕ) : ℝ)))) := by
          rw [pow_succ]
          ring
      _ = (n : ℝ) ^ (k + 1) / (k + 1 : ℝ) * Real.sqrt (techProd k) *
            (Real.sqrt ((n : ℝ) / ((n - (k + 1) : ℕ) : ℝ)) *
              Real.sqrt (((n - (k + 1)).factorial : ℝ) / ((n + (k + 1)).factorial : ℝ)) *
              ((k + 1 : ℝ) * Real.sqrt ((((k + 1 : ℝ) - 1 / 2) * ((k + 1 : ℝ) + 1 / 2)) /
                (k + 1 : ℝ) ^ 2))) := by
          rw [hsqrt_comb]
      _ = (n : ℝ) ^ (k + 1) * Real.sqrt ((n : ℝ) / ((n - (k + 1) : ℕ) : ℝ)) *
            Real.sqrt (((n - (k + 1)).factorial : ℝ) / ((n + (k + 1)).factorial : ℝ)) *
            (Real.sqrt (techProd k) * Real.sqrt ((((k + 1 : ℝ) - 1 / 2) * ((k + 1 : ℝ) + 1 / 2)) /
              (k + 1 : ℝ) ^ 2)) := by
          field_simp

theorem leadingCoeff_gramPoly_eq_prod {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    (gramPoly n k).leadingCoeff = 2 ^ k * ∏ i ∈ range k, gramAlpha n i := by
  induction k with
  | zero =>
    simp [gramPoly_zero n hn]
  | succ k ih =>
    rw [Finset.prod_range_succ, pow_succ', mul_assoc,
      leadingCoeff_gramPoly_succ_div hn hk, ih (Nat.lt_of_succ_lt hk)]
    ring

/-- Exact formula for the leading Gram coefficient of `X^k` (`k < n`). -/
theorem gramCoeff_X_pow_eq {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    gramCoeff n k (X ^ k) =
      (2 * (n : ℝ))⁻¹ ^ k * Real.sqrt (((n - k : ℕ) : ℝ) / (n : ℝ)) *
        Real.sqrt (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ)) /
        Real.sqrt (techProd k) := by
  rw [gramCoeff_eq_leadingCoeff_div hn hk (natDegree_X_pow k), leadingCoeff_X_pow,
    leadingCoeff_gramPoly_eq_prod hn hk, prod_gramAlpha hk]
  have h2 : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hnk : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hfac1 : (0 : ℝ) < ((n - k).factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  have hfac2 : (0 : ℝ) < ((n + k).factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  have htech : 0 < techProd k := techProd_pos k
  have hs1 : Real.sqrt ((n : ℝ) / ((n - k : ℕ) : ℝ)) *
      Real.sqrt (((n - k : ℕ) : ℝ) / (n : ℝ)) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show (n : ℝ) / ((n - k : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) / (n : ℝ)) = 1 by field_simp]
    exact Real.sqrt_one
  have hs2 : Real.sqrt (((n - k).factorial : ℝ) / ((n + k).factorial : ℝ)) *
      Real.sqrt (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ)) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show ((n - k).factorial : ℝ) / ((n + k).factorial : ℝ) *
        (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ)) = 1 by field_simp]
    exact Real.sqrt_one
  have hpow : (2 * (n : ℝ))⁻¹ ^ k = ((2 : ℝ) ^ k * (n : ℝ) ^ k)⁻¹ := by
    rw [inv_pow, mul_pow]
  rw [hpow, div_eq_mul_inv]
  have hsq1 : Real.sqrt ((n : ℝ) / ((n - k : ℕ) : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.2 (by positivity)).ne'
  have hsq2 : Real.sqrt (((n - k).factorial : ℝ) / ((n + k).factorial : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.2 (by positivity)).ne'
  have hsq3 : Real.sqrt (techProd k) ≠ 0 := (Real.sqrt_pos.2 htech).ne'
  field_simp
  have hmul : (Real.sqrt ((n : ℝ) / ((n - k : ℕ) : ℝ)) *
      Real.sqrt (((n - k : ℕ) : ℝ) / (n : ℝ))) *
      (Real.sqrt (((n - k).factorial : ℝ) / ((n + k).factorial : ℝ)) *
        Real.sqrt (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ))) = 1 := by
    rw [hs1, hs2, mul_one]
  linarith

/-- Two-sided quantitative bounds on the leading Gram coefficient `gramCoeff n k (X^k)` for
`k < n`. -/
theorem gramCoeff_X_pow_bounds {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    (1 / Real.sqrt (n : ℝ)) * (2 * (n : ℝ))⁻¹ ^ k *
        Real.sqrt (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ)) ≤ gramCoeff n k (X ^ k) ∧
      gramCoeff n k (X ^ k) ≤
        2 * (2 * (n : ℝ))⁻¹ ^ k *
          Real.sqrt (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ)) := by
  rw [gramCoeff_X_pow_eq hn hk]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hnk_ge : (1 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - k)
  have hnk_le : ((n - k : ℕ) : ℝ) ≤ n := by exact_mod_cast (Nat.sub_le n k)
  have htech_lb : (3 : ℝ) / 8 ≤ techProd k := three_eighths_le_techProd k
  have htech_ub : techProd k ≤ 1 := techProd_le_one k
  have hsqrt_tech_ub : Real.sqrt (techProd k) ≤ 1 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by simpa using htech_ub⟩
  have hsqrt_tech_lb : (1 : ℝ) / 2 ≤ Real.sqrt (techProd k) := by
    refine Real.le_sqrt_of_sq_le ?_
    linarith
  have hpow_nonneg : 0 ≤ (2 * (n : ℝ))⁻¹ ^ k := by positivity
  have hfac_nonneg : 0 ≤ Real.sqrt (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ)) := by
    positivity
  refine ⟨?_, ?_⟩
  · have h1 : 1 / Real.sqrt (n : ℝ) ≤ Real.sqrt (((n - k : ℕ) : ℝ) / (n : ℝ)) := by
      rw [Real.sqrt_div (by positivity), one_div, div_eq_mul_inv]
      exact le_mul_of_one_le_left (by positivity) (Real.one_le_sqrt.2 hnk_ge)
    have h2 : (2 * (n : ℝ))⁻¹ ^ k * Real.sqrt (((n - k : ℕ) : ℝ) / (n : ℝ)) *
        Real.sqrt (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ)) ≤
        (2 * (n : ℝ))⁻¹ ^ k * Real.sqrt (((n - k : ℕ) : ℝ) / (n : ℝ)) *
          Real.sqrt (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ)) / Real.sqrt (techProd k) :=
      le_div_self (by positivity) (Real.sqrt_pos.2 (techProd_pos k)) hsqrt_tech_ub
    calc (1 / Real.sqrt (n : ℝ)) * (2 * (n : ℝ))⁻¹ ^ k *
          Real.sqrt (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ))
        = (2 * (n : ℝ))⁻¹ ^ k * (1 / Real.sqrt (n : ℝ)) *
            Real.sqrt (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ)) := by ring
      _ ≤ (2 * (n : ℝ))⁻¹ ^ k * Real.sqrt (((n - k : ℕ) : ℝ) / (n : ℝ)) *
            Real.sqrt (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ)) := by
          gcongr
      _ ≤ _ := h2
  · have h1 : Real.sqrt (((n - k : ℕ) : ℝ) / (n : ℝ)) ≤ 1 := by
      rw [Real.sqrt_le_one, div_le_one hn0]
      exact hnk_le
    calc (2 * (n : ℝ))⁻¹ ^ k * Real.sqrt (((n - k : ℕ) : ℝ) / (n : ℝ)) *
          Real.sqrt (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ)) / Real.sqrt (techProd k)
        ≤ (2 * (n : ℝ))⁻¹ ^ k * 1 *
            Real.sqrt (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ)) / (1 / 2) := by
          gcongr
      _ = 2 * (2 * (n : ℝ))⁻¹ ^ k *
            Real.sqrt (((n + k).factorial : ℝ) / ((n - k).factorial : ℝ)) := by ring

end Cslib.DiscreteChebyshev
