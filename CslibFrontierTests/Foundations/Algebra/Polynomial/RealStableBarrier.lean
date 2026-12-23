/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Foundations.Algebra.Polynomial.RealStable
import Mathlib.Tactic.Linarith
import CslibFrontier.Foundations.Algebra.Polynomial.HerglotzPartialFraction
import Mathlib.Tactic.NormNum
import CslibFrontier.Foundations.Algebra.Polynomial.RealStableBarrier
-- `import all` so `#print axioms` resolves Mathlib's private `dist_nonneg'` leaked through
-- `PseudoMetricSpace.edist` under `backward.privateInPublic` in Lean 4.38.
import all Mathlib.Topology.MetricSpace.Pseudo.Defs -- shake: keep

/-!
# Real-stable polynomial, Herglotz partial fraction, and barrier tests

Consolidated tests and axiom audits for real-stable polynomials, Herglotz
partial fractions, and real-stable polynomial barriers.
-/

set_option linter.privateModule false

/-! ## Tests for Real-Stable Multivariate Polynomials -/
namespace CslibFrontierTests.Foundations.Algebra.Polynomial.RealStable

open Cslib.RealStable MvPolynomial
open Cslib.ForMathlib.MvPolynomial (IsRealStable)

example : IsRealStable (X (0 : Fin 1) + 1 : MvPolynomial (Fin 1) ℝ) := by
  refine Or.inr fun z hz hev => ?_
  simp only [map_add, MvPolynomial.aeval_X, map_one] at hev
  have := congrArg Complex.im hev
  simp only [Complex.add_im, Complex.one_im, add_zero, Complex.zero_im] at this
  linarith [hz 0]

example :
    IsRealStable ((X (0 : Fin 1) + 1 : MvPolynomial (Fin 1) ℝ) +
      C (-2 : ℝ) * pderiv 0 (X (0 : Fin 1) + 1 : MvPolynomial (Fin 1) ℝ)) :=
  isRealStable_add_mul_pderiv (by
    refine Or.inr fun z hz hev => ?_
    simp only [map_add, MvPolynomial.aeval_X, map_one] at hev
    have := congrArg Complex.im hev
    simp only [Complex.add_im, Complex.one_im, add_zero, Complex.zero_im] at this
    linarith [hz 0]) 0 (-2)

end CslibFrontierTests.Foundations.Algebra.Polynomial.RealStable

/-! ## Tests for Herglotz Partial-Fraction Representation -/
namespace CslibFrontierTests.Foundations.Algebra.Polynomial.HerglotzPartialFraction

open Cslib.RealStable

/-- Concrete rational Pick function `(w + 3) / (w + 2) = 1 + 1 / (w + 2)` on `[-1/2, ∞)`. -/
example :
    ∃ (c₀ : ℝ) (k : ℕ) (α b : Fin k → ℝ), 0 ≤ c₀ ∧
      (∀ l : Fin k, 0 < α l ∧ (2 : ℝ) ≤ b l) ∧
      (∀ w : ℝ, -(1 / 2 : ℝ) ≤ w →
        (_root_.Polynomial.X + _root_.Polynomial.C (3 : ℝ)).eval w /
            (_root_.Polynomial.X + _root_.Polynomial.C (2 : ℝ)).eval w =
          c₀ + ∑ l : Fin k, α l / (w + b l) ∧
        HasDerivAt (fun x => (_root_.Polynomial.X + _root_.Polynomial.C (3 : ℝ)).eval x /
            (_root_.Polynomial.X + _root_.Polynomial.C (2 : ℝ)).eval x)
          (-∑ l : Fin k, α l / (w + b l) ^ 2) w) := by
  have hA : (_root_.Polynomial.X + _root_.Polynomial.C (2 : ℝ)).Monic :=
    _root_.Polynomial.monic_X_add_C 2
  have hsplit : (_root_.Polynomial.X + _root_.Polynomial.C (2 : ℝ)).roots.card =
      (_root_.Polynomial.X + _root_.Polynomial.C (2 : ℝ)).natDegree := by simp
  refine rational_herglotz_partial_fraction hA hsplit (B_lo := 2) (Δ := 1 / 2)
    (by norm_num) (fun r hr => by simp at hr; linarith) (by norm_num) ?_ ?_
  · intro x hx
    simp only [_root_.Polynomial.eval_add, _root_.Polynomial.eval_X, _root_.Polynomial.eval_C]
    exact div_nonneg (by linarith) (by linarith)
  · intro z hz
    simp only [_root_.Polynomial.map_add, _root_.Polynomial.map_X, _root_.Polynomial.map_C,
      _root_.Polynomial.eval_add, _root_.Polynomial.eval_X, _root_.Polynomial.eval_C,
      Complex.coe_algebraMap]
    have hAz : z + 2 ≠ 0 := fun h0 => by
      have him := congrArg Complex.im h0; simp at him; linarith
    have hden : 0 < Complex.normSq (z + 2) := Complex.normSq_pos.mpr hAz
    rw [Complex.div_im]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
    have hnum : z.im * (z.re + 2) - (z.re + 3) * z.im ≤ 0 := by linarith
    have hd := div_nonpos_of_nonpos_of_nonneg hnum hden.le
    rw [sub_div] at hd
    simpa [← sub_div] using hd

/--
info: 'Cslib.RealStable.rational_herglotz_partial_fraction' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RealStable.rational_herglotz_partial_fraction

end CslibFrontierTests.Foundations.Algebra.Polynomial.HerglotzPartialFraction

/-! ## Tests for Multivariate `1 + ∂_k` Lower-Shift Barrier -/
namespace CslibFrontierTests.Foundations.Algebra.Polynomial.RealStableBarrier

open Cslib.RealStable MvPolynomial
open Cslib.ForMathlib.MvPolynomial (IsRealStable)

/-- Concrete unfactored bivariate example `p(x₀, x₁) = (x₀ + 3)(x₁ + 3) - 1` at `(0, 0)` with
`Δ = 1 / 2` (exercising genuine bivariate coupling `7 / 19 < 3 / 8`). -/
example :
    let p : MvPolynomial (Fin 2) ℝ := (X 0 + C 3) * (X 1 + C 3) - 1
    IsRealStable (p + pderiv 0 p) ∧
      (∀ v : Fin 2 → ℝ, (∀ i, Function.update (0 : Fin 2 → ℝ) 0 (-(1 / 2)) i ≤ v i) →
        0 < eval v (p + pderiv 0 p)) ∧
      eval (Function.update (0 : Fin 2 → ℝ) 0 (-(1 / 2))) (pderiv 1 (p + pderiv 0 p)) /
          eval (Function.update (0 : Fin 2 → ℝ) 0 (-(1 / 2))) (p + pderiv 0 p) ≤
        eval 0 (pderiv 1 p) / eval 0 p := by
  intro p
  have hp : IsRealStable p := by
    refine Or.inr fun z hz h0 => ?_
    simp only [p, map_sub, map_mul, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Complex.coe_algebraMap, map_one, sub_eq_zero] at h0
    have him := congrArg Complex.im h0; have hre := congrArg Complex.re h0
    simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, add_zero, Complex.one_im, Complex.one_re] at him hre
    have h0im : 0 < (z 0).im := hz 0
    have h1im : 0 < (z 1).im := hz 1
    have key : (z 0).im * (((z 1).re + 3) ^ 2 + (z 1).im ^ 2) = -(z 1).im := by
      linear_combination ((z 1).re + 3) * him - (z 1).im * hre
    have hnn : 0 ≤ (z 0).im * (((z 1).re + 3) ^ 2 + (z 1).im ^ 2) := by positivity
    linarith
  have hpos : ∀ v : Fin 2 → ℝ, (∀ i, (0 : ℝ) ≤ v i) → 0 < eval v p := fun v hv => by
    simp only [p, map_sub, MvPolynomial.eval_mul, MvPolynomial.eval_add,
      MvPolynomial.eval_X, MvPolynomial.eval_C, map_one]
    nlinarith [hv 0, hv 1]
  have hs : eval 0 (pderiv 0 p) / eval 0 p ≤ (1 - (1 / 2 : ℝ)) / ((1 / 2) * (2 - 1 / 2)) := by
    simp [p]; norm_num
  have hbar := lower_shift_barrier hp 0 0 (Δ := 1 / 2) (by norm_num) (by norm_num) hpos hs
  have hupd : Function.update (0 : Fin 2 → ℝ) 0 ((0 : Fin 2 → ℝ) 0 - 1 / 2) =
      Function.update (0 : Fin 2 → ℝ) 0 (-(1 / 2)) := by simp
  rw [hupd] at hbar
  exact ⟨hbar.1, hbar.2.1, hbar.2.2 1 (by decide)⟩

/--
info: 'Cslib.RealStable.shiftPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RealStable.shiftPoly

/--
info: 'Cslib.RealStable.eval_shiftPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RealStable.eval_shiftPoly

/--
info: 'Cslib.RealStable.isRealStable_shiftPoly' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RealStable.isRealStable_shiftPoly

/--
info: 'Cslib.RealStable.pderiv_shiftPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RealStable.pderiv_shiftPoly

/--
info: 'Cslib.RealStable.lower_shift_barrier' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.RealStable.lower_shift_barrier

end CslibFrontierTests.Foundations.Algebra.Polynomial.RealStableBarrier
