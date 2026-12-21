/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
import CslibFrontier.Computability.QueryComplexity.PaturiSymmetric.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Foundations.Analysis.CoppersmithRivlin
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatDegree
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Paturi's tight characterization of approximate degree for symmetric Boolean functions

This module formalizes Paturi's tight characterization of the bounded-error approximate degree of
every symmetric Boolean function `f : BitString n → Bool` [Paturi1992], showing
`approxDegree ε f = Θ_ε(√(n · Γ(n, a)))`, where `Γ(n, a)` (`transitionParam`) measures the closest
Hamming-weight transition of `f`'s profile `a` to the boundary `{0, n}`.

The underlying pure `ℝ[X]` analysis—Coppersmith–Rivlin global bounds, generalized interior
Ehlich–Zeller boundedness, and the interior derivative-degree inequality
`Cslib.ForMathlib.Polynomial.mul_mul_sq_le_of_deriv_at_interior`—lives in
`CslibFrontier.Foundations.Analysis.CoppersmithRivlin`, while the one-sided Fejér-bump
interpolant (`leftBumpPoly`, `natDegree_leftBumpPoly_le`, `leftBumpPoly_error_le`) lives in
`CslibFrontier.Computability.QueryComplexity.PaturiSymmetric.Basic`.

## Main definitions

* `Cslib.QueryComplexity.PaturiSymmetric.transitionParam`: Paturi's transition parameter `Γ(n, a)`,
  the maximum of `min (j + 1) (n - j)` over adjacent weight transitions `a j ≠ a (j + 1)`.

## Main results

* **Symmetrization bridges** (`exists_univariate_approx_of_isSymmetric`,
  `approxDegree_le_of_univariate_approx`): Minsky–Papert reduction between `approxDegree ε f` and
  univariate polynomial approximation of the profile `a` on `{0, …, n}`.
* **Paturi lower, upper, and tight bounds** (`paturi_approxDegree_lower_bound`,
  `paturi_approxDegree_upper_bound`, `paturi_approxDegree_tight`,
  `paturi_approxDegree_third_tight`) [Paturi1992]: two-sided `Θ_ε(√(n · Γ(n, a)))`
  characterization for every `0 < ε < 1 / 2`.
* **Threshold and majority corollaries** (`approxDegree_threshold_tight`,
  `approxDegree_majority_tight`): tight `1 / 3`-error bounds for `Cslib.threshold` and
  `Cslib.majority`.

## References

* [R. Paturi, *On the degree of polynomials that approximate symmetric Boolean
  functions*][Paturi1992]
-/

namespace Cslib.QueryComplexity.PaturiSymmetric

open scoped BigOperators NNReal
open Finset Polynomial Real
open Cslib.ForMathlib.Polynomial (mul_mul_sq_le_of_deriv_at_interior)
open Cslib.BitString

/-! ### Section 1: Minsky–Papert Symmetrization Bridges -/

/-- Minsky–Papert symmetrization for approximate degree: any symmetric Boolean function `f` with
profile `a : ℕ → Bool` admits a univariate polynomial of degree at most `approxDegree ε f`
approximating `bitVal ℝ (a k)` within `ε` on `{0, …, n}`. -/
public theorem exists_univariate_approx_of_isSymmetric {n : ℕ} {f : BooleanFunction n}
    {a : ℕ → Bool} (ha : ∀ x : BitString n, a (weight x) = f x) (ε : ℝ≥0) :
    ∃ q : ℝ[X], q.natDegree ≤ approxDegree ε f ∧
      ∀ k ≤ n, |q.eval (k : ℝ) - bitVal ℝ (a k)| ≤ (ε : ℝ) := by
  obtain ⟨p, hp_mem, hp_approx⟩ := exists_mem_lowDegree_approxDegree (ε := ε) (f := f)
  obtain ⟨q, hq_deg, hq_eval⟩ := exists_natDegree_le_eval_eq_layerAverage hp_mem
  refine ⟨q, hq_deg, fun k hk => ?_⟩
  have hsne : (univ.filter fun x : BitString n => weight x = k).Nonempty := by
    simpa only [weightLayer] using weightLayer_nonempty hk
  rw [hq_eval k (by simpa only [Fintype.card_fin] using hk), layerAverage,
    ← Finset.expect_const hsne (bitVal ℝ (a k)), ← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans <| Finset.expect_le hsne fun x hx => by
    simpa only [← (mem_filter.mp hx).2, ha x] using hp_approx x

/-- Converse Minsky–Papert symmetrization: a univariate polynomial `q` of degree at most `D`
approximating the symmetric profile `a` within `ε` on `{0, …, n}` certifies
`approxDegree ε f ≤ D`. -/
public theorem approxDegree_le_of_univariate_approx {n D : ℕ} {f : BooleanFunction n}
    {a : ℕ → Bool} (ha : ∀ x : BitString n, a (weight x) = f x) {ε : ℝ≥0}
    {q : ℝ[X]} (hq_deg : q.natDegree ≤ D)
    (hq_approx : ∀ k ≤ n, |q.eval (k : ℝ) - bitVal ℝ (a k)| ≤ (ε : ℝ)) :
    approxDegree ε f ≤ D :=
  approxDegree_le_of_mem_lowDegree (lowDegree_mono hq_deg (eval_weight_mem_lowDegree q)) fun x =>
    ha x ▸ hq_approx (weight x) (by simpa only [Fintype.card_fin] using weight_le x)

/-! ### Section 2: Transition Parameter and Paturi Lower Bound -/

/-- Paturi's transition parameter `Γ(n, a)`: the maximum of `min (j + 1) (n - j)` over all
adjacent Hamming weight transitions `a j ≠ a (j + 1)` with `j < n` (and `0` if `a` is constant
on `{0, …, n}`). -/
@[expose]
public def transitionParam (n : ℕ) (a : ℕ → Bool) : ℕ :=
  ((range n).filter (fun j => a j ≠ a (j + 1))).sup (fun j => min (j + 1) (n - j))

/-- The transition parameter satisfies `2 * transitionParam n a ≤ n + 1`. -/
public theorem two_mul_transitionParam_le (n : ℕ) (a : ℕ → Bool) :
    2 * transitionParam n a ≤ n + 1 := by
  have h : transitionParam n a ≤ (n + 1) / 2 := Finset.sup_le fun j _ => by omega
  omega

/-- A positive transition parameter is witnessed by an adjacent weight transition `a j ≠ a (j + 1)`
with `min (j + 1) (n - j) = transitionParam n a`. -/
public theorem exists_transition_of_transitionParam_pos {n : ℕ} {a : ℕ → Bool}
    (hpos : 0 < transitionParam n a) :
    ∃ j < n, a j ≠ a (j + 1) ∧ min (j + 1) (n - j) = transitionParam n a := by
  have hsne : ((range n).filter fun j => a j ≠ a (j + 1)).Nonempty :=
    Finset.nonempty_of_ne_empty fun h => by simp [transitionParam, h] at hpos
  obtain ⟨j, hj, hsup⟩ := Finset.exists_mem_eq_sup _ hsne fun j => min (j + 1) (n - j)
  exact ⟨j, mem_range.mp (mem_filter.mp hj).1, (mem_filter.mp hj).2, hsup.symm⟩

/-- A symmetric profile `a` is constant on the middle plateau
`[transitionParam n a, n - transitionParam n a]`. -/
public theorem eq_of_transitionParam_le {n : ℕ} {a : ℕ → Bool} {j : ℕ}
    (hlo : transitionParam n a ≤ j) (hhi : j ≤ n - transitionParam n a) :
    a j = a (transitionParam n a) := by
  induction j, hlo using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    refine Eq.trans ?_ (ih (by omega))
    by_contra hne
    have hle : min (m + 1) (n - m) ≤ transitionParam n a :=
      Finset.le_sup (f := fun i => min (i + 1) (n - i))
        (mem_filter.mpr ⟨mem_range.mpr (by omega), Ne.symm hne⟩)
    omega

/-- For `1 ≤ t ≤ n`, the transition parameter of the threshold profile `fun j => decide (t ≤ j)`
is `min t (n - t + 1)`. -/
public theorem transitionParam_threshold {n t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n) :
    transitionParam n (fun j => decide (t ≤ j)) = min t (n - t + 1) := by
  have hfilt : (range n).filter (fun j => decide (t ≤ j) ≠ decide (t ≤ j + 1)) = {t - 1} := by
    ext j
    simp only [mem_filter, mem_range, mem_singleton, ne_eq, decide_eq_decide]
    omega
  simp only [transitionParam, hfilt, sup_singleton]
  omega

/-- Paturi's lower bound for every symmetric Boolean function: if `a (weight x) = f x` and
`ε < 1 / 2`, then
`(1 - 2 * ε) ^ 2 * n * Γ(n, a) ≤ 6_000_000 * (1 + ε) ^ 2 * (approxDegree ε f) ^ 2`. -/
public theorem paturi_approxDegree_lower_bound {n : ℕ} {f : BooleanFunction n}
    {a : ℕ → Bool} (ha : ∀ x : BitString n, a (weight x) = f x)
    {ε : ℝ≥0} (hε : (ε : ℝ) < 1 / 2) :
    (1 - 2 * (ε : ℝ)) ^ 2 * (n : ℝ) * (transitionParam n a : ℝ) ≤
      6_000_000 * (1 + (ε : ℝ)) ^ 2 * (approxDegree ε f : ℝ) ^ 2 := by
  set Γ := transitionParam n a
  by_cases hΓ : Γ = 0
  · simp only [hΓ, Nat.cast_zero, mul_zero]
    positivity
  obtain ⟨j, hjn, hne, hmin⟩ := exists_transition_of_transitionParam_pos (Nat.pos_of_ne_zero hΓ)
  obtain ⟨q, hq_deg, hq_approx⟩ := exists_univariate_approx_of_isSymmetric ha ε
  have hB : ∀ m ≤ n, |q.eval (m : ℝ)| ≤ 1 + (ε : ℝ) := fun m hm =>
    by linarith [abs_sub_abs_le_abs_sub (q.eval (m : ℝ)) (bitVal ℝ (a m)), hq_approx m hm,
      show |bitVal ℝ (a m)| ≤ 1 by cases a m <;> norm_num [bitVal]]
  have hjump : 1 - 2 * (ε : ℝ) ≤ |q.eval ((j : ℝ) + 1) - q.eval (j : ℝ)| := by
    have hbit : |bitVal ℝ (a (j + 1)) - bitVal ℝ (a j)| = 1 := by
      cases h1 : a j <;> cases h2 : a (j + 1) <;> simp_all [bitVal]
    linarith [abs_sub_le (bitVal ℝ (a (j + 1))) (q.eval ((j : ℝ) + 1)) (q.eval (j : ℝ)),
      abs_sub_le (bitVal ℝ (a (j + 1))) (q.eval (j : ℝ)) (bitVal ℝ (a j)),
      abs_sub_comm (q.eval ((j : ℝ) + 1)) (bitVal ℝ (a (j + 1))), hq_approx j hjn.le,
      show |q.eval ((j : ℝ) + 1) - bitVal ℝ (a (j + 1))| ≤ ε by
        simpa only [Nat.cast_add, Nat.cast_one] using hq_approx (j + 1) hjn]
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (fun x => q.eval x)
    (by linarith : (j : ℝ) < (j : ℝ) + 1)
    (by fun_prop : Differentiable ℝ (fun x => q.eval x)).continuous.continuousOn (by fun_prop)
  linarith only [mul_mul_sq_le_of_deriv_at_interior (k := Γ) (ξ := ξ) hq_deg
    (by linarith : 0 ≤ 1 - 2 * (ε : ℝ)) (by linarith [ε.coe_nonneg]) hB
    ⟨by cast_linarith only [hξ.1, show Γ ≤ j + 1 by omega],
     by cast_linarith only [hξ.2, show j + Γ ≤ n by omega]⟩
    (by rwa [← (q.hasDerivAt ξ).deriv, hslope, add_sub_cancel_left, div_one])]

/-! ### Section 3: Fejér-Bump Upper Bound and Tight Characterization -/

private theorem fejerBump_approx {n r : ℕ} {a : ℕ → Bool}
    (hΓ : 1 ≤ transitionParam n a) (hΓn : 16 * transitionParam n a ≤ n) (hr : 1 ≤ r) :
    ∃ Q : ℝ[X], Q.natDegree ≤ r - 1 ∧
      ∀ j ≤ n, |Q.eval (j : ℝ) - bitVal ℝ (a j)| ≤
        120 * (n : ℝ) * (transitionParam n a : ℝ) / (r : ℝ) ^ 2 := by
  set Γ := transitionParam n a
  set c := bitVal ℝ (a Γ)
  set wL : ℕ → ℝ := fun m => bitVal ℝ (a m) - c
  set wR : ℕ → ℝ := fun m => bitVal ℝ (a (n - m)) - c
  set aff : ℝ[X] := C (1 : ℝ) - C (2 / (n : ℝ)) * X
  set Q : ℝ[X] := C c + (leftBumpPoly r n Γ wL).comp aff + (leftBumpPoly r n Γ wR).comp (-aff)
  refine ⟨Q, ?_, fun j hjn => ?_⟩
  · have hL := natDegree_leftBumpPoly_le r n Γ wL
    have hR := natDegree_leftBumpPoly_le r n Γ wR
    nat_degree
  have hw m : |bitVal ℝ (a m) - c| ≤ 1 := by cases a m <;> cases h : a Γ <;> norm_num [c, h, bitVal]
  have haff_j : aff.eval (j : ℝ) = 1 - 2 * (j : ℝ) / (n : ℝ) := by
    simp [aff, div_mul_eq_mul_div]
  have hnaff_j : (-aff).eval (j : ℝ) = 1 - 2 * ((n - j : ℕ) : ℝ) / (n : ℝ) := by
    have : 0 < n := by omega
    rw [eval_neg, haff_j, Nat.cast_sub hjn]
    field_simp
    ring
  have htarget : c + (if j < Γ then wL j else 0) + (if n - j < Γ then wR (n - j) else 0) =
      bitVal ℝ (a j) := by
    split_ifs with h1 h2 h2
    · omega
    · simp [wL]
    · simp [wR, show n - (n - j) = j by omega]
    · simpa [c] using congrArg (bitVal ℝ)
        (eq_of_transitionParam_le (n := n) (a := a) (j := j) (by omega) (by omega)).symm
  rw [show Q.eval (j : ℝ) - bitVal ℝ (a j) =
      ((leftBumpPoly r n Γ wL).eval (1 - 2 * (j : ℝ) / (n : ℝ)) - if j < Γ then wL j else 0) +
      ((leftBumpPoly r n Γ wR).eval (1 - 2 * ((n - j : ℕ) : ℝ) / (n : ℝ)) -
        if n - j < Γ then wR (n - j) else 0) by
    simp only [Q, eval_add, eval_C, eval_comp, haff_j, hnaff_j]
    linarith only [htarget]]
  exact (abs_add_le _ _).trans <|
    (add_le_add (leftBumpPoly_error_le hΓn hr (fun m _ => hw m) hjn)
      (leftBumpPoly_error_le hΓn hr (fun m _ => hw (n - m)) (by omega : n - j ≤ n))).trans_eq
      (by ring)

/-- Paturi's upper bound for every symmetric Boolean function: for every `ε > 0`,
`approxDegree ε f ≤ √(120 * n * Γ(n, a) / ε)`. -/
public theorem paturi_approxDegree_upper_bound {n : ℕ} {f : BooleanFunction n}
    {a : ℕ → Bool} (ha : ∀ x : BitString n, a (weight x) = f x)
    {ε : ℝ≥0} (hε : 0 < (ε : ℝ)) :
    (approxDegree ε f : ℝ) ≤
      Real.sqrt (120 * (n : ℝ) * (transitionParam n a : ℝ) / (ε : ℝ)) := by
  set Γ := transitionParam n a
  by_cases hΓ : Γ = 0
  · refine (Nat.cast_le.mpr <| approxDegree_le_of_univariate_approx ha (D := 0) (ε := ε)
        (q := C (bitVal ℝ (a 0))) (by simp) fun k hk => by
          have h := eq_of_transitionParam_le (n := n) (a := a) (j := k) (by omega) (by omega)
          simpa only [eval_C, show transitionParam n a = 0 from hΓ, h, sub_self, abs_zero]
            using hε.le).trans (Nat.cast_zero.trans_le (Real.sqrt_nonneg _))
  by_cases hεhalf : (1 / 2 : ℝ) ≤ (ε : ℝ)
  · rw [approxDegree_eq_zero_of_le hεhalf, Nat.cast_zero]
    positivity
  have hΓ1 : 1 ≤ Γ := Nat.pos_of_ne_zero hΓ
  by_cases hΓn : 16 * Γ ≤ n
  · set S := Real.sqrt (120 * (n : ℝ) * (Γ : ℝ) / (ε : ℝ))
    have : 0 < n := by omega
    have hSpos : 0 < S := by positivity
    set r := Nat.ceil S
    have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hSpos).ne'
    obtain ⟨Q, hQ_deg, hQ_err⟩ := fejerBump_approx (a := a) hΓ1 hΓn hr1
    have hbound : 120 * (n : ℝ) * (Γ : ℝ) / (r : ℝ) ^ 2 ≤ (ε : ℝ) := by
      rw [div_le_iff₀ (by positivity), ← div_le_iff₀' hε]
      exact (Real.sq_sqrt (by positivity)).symm.trans_le <|
        pow_le_pow_left₀ hSpos.le (Nat.le_ceil S) 2
    have hdeg : (approxDegree ε f : ℝ) + 1 ≤ (r : ℝ) := by
      have := approxDegree_le_of_univariate_approx ha hQ_deg fun j hj => (hQ_err j hj).trans hbound
      exact_mod_cast (by omega : approxDegree ε f + 1 ≤ r)
    linarith [Nat.ceil_lt_add_one hSpos.le]
  · refine (Nat.cast_le.mpr (approxDegree_le_card (ε := ε) (f := f))).trans ?_
    rw [Real.le_sqrt (by positivity) (by positivity), le_div_iff₀ hε]
    cast_nlinarith [show n ≤ 16 * Γ by omega, hεhalf, hε]

/-- Paturi's two-sided characterization for every symmetric Boolean function at any error
`0 < ε < 1 / 2`: `approxDegree ε f = Θ_ε(√(n * Γ(n, a)))`. -/
public theorem paturi_approxDegree_tight {n : ℕ} {f : BooleanFunction n}
    {a : ℕ → Bool} (ha : ∀ x : BitString n, a (weight x) = f x)
    {ε : ℝ≥0} (hε0 : 0 < (ε : ℝ)) (hεhalf : (ε : ℝ) < 1 / 2) :
    ((1 - 2 * (ε : ℝ)) / (2500 * (1 + (ε : ℝ)))) *
        Real.sqrt ((n : ℝ) * (transitionParam n a : ℝ)) ≤ (approxDegree ε f : ℝ) ∧
      (approxDegree ε f : ℝ) ≤
        Real.sqrt (120 * (n : ℝ) * (transitionParam n a : ℝ) / (ε : ℝ)) := by
  refine ⟨?_, paturi_approxDegree_upper_bound ha hε0⟩
  have hlb := paturi_approxDegree_lower_bound ha hεhalf
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith only [hlb, sq_nonneg ((1 + (ε : ℝ)) * (approxDegree ε f : ℝ))]

/-- Standard `1 / 3`-error Paturi characterization [Paturi1992]:
`√(n * Γ(n, a)) / 10000 ≤ approxDegree (1 / 3) f ≤ 20 * √(n * Γ(n, a))`. -/
public theorem paturi_approxDegree_third_tight {n : ℕ} {f : BooleanFunction n}
    {a : ℕ → Bool} (ha : ∀ x : BitString n, a (weight x) = f x) :
    Real.sqrt ((n : ℝ) * (transitionParam n a : ℝ)) / 10000 ≤ (approxDegree (1 / 3) f : ℝ) ∧
      (approxDegree (1 / 3) f : ℝ) ≤ 20 * Real.sqrt ((n : ℝ) * (transitionParam n a : ℝ)) := by
  obtain ⟨hlb, hub⟩ := paturi_approxDegree_tight ha (ε := (1 / 3 : ℝ≥0))
    (by norm_num) (by norm_num)
  rw [show ((1 / 3 : ℝ≥0) : ℝ) = 1 / 3 by norm_num] at hlb hub
  refine ⟨by linarith only [hlb], hub.trans ?_⟩
  rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith only [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) (transitionParam n a)]

/-- Tight Paturi characterization for `Cslib.threshold n t` (`1 ≤ t ≤ n`) [Paturi1992]:
`approxDegree (1 / 3) (Cslib.threshold n t) = Θ(√(n * min t (n - t + 1)))`. -/
public theorem approxDegree_threshold_tight {n t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n) :
    Real.sqrt ((n : ℝ) * ((min t (n - t + 1) : ℕ) : ℝ)) / 10000 ≤
        (approxDegree (1 / 3) (Cslib.threshold n t) : ℝ) ∧
      (approxDegree (1 / 3) (Cslib.threshold n t) : ℝ) ≤
        20 * Real.sqrt ((n : ℝ) * ((min t (n - t + 1) : ℕ) : ℝ)) := by
  simpa only [transitionParam_threshold ht1 htn] using
    paturi_approxDegree_third_tight (f := Cslib.threshold n t) (a := fun j => decide (t ≤ j))
      fun _ => rfl

/-- Tight linear Paturi characterization for `Cslib.majority n` (`1 ≤ n`) [Paturi1992]:
`n / 20000 ≤ approxDegree (1 / 3) (Cslib.majority n) ≤ 20 * n`. -/
public theorem approxDegree_majority_tight {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / 20000 ≤ (approxDegree (1 / 3) (Cslib.majority n) : ℝ) ∧
      (approxDegree (1 / 3) (Cslib.majority n) : ℝ) ≤ 20 * (n : ℝ) := by
  obtain ⟨hlb, hub⟩ := approxDegree_threshold_tight (n := n) (t := (n + 1) / 2)
    (by omega) (by omega)
  rw [show min ((n + 1) / 2) (n - (n + 1) / 2 + 1) = (n + 1) / 2 by omega] at hlb hub
  have hlo : (n : ℝ) / 2 ≤ Real.sqrt ((n : ℝ) * (((n + 1) / 2 : ℕ) : ℝ)) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    cast_nlinarith [show n ≤ 2 * ((n + 1) / 2) by omega]
  have hhi : Real.sqrt ((n : ℝ) * (((n + 1) / 2 : ℕ) : ℝ)) ≤ (n : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    cast_nlinarith [show (n + 1) / 2 ≤ n by omega]
  rw [Cslib.majority]
  exact ⟨by linarith only [hlb, hlo], by linarith only [hub, hhi]⟩

end Cslib.QueryComplexity.PaturiSymmetric
