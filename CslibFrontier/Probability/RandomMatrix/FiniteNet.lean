/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF
public import Mathlib.Analysis.CStarAlgebra.Matrix
import CslibFrontier.Foundations.Analysis.Normed.FiniteNet
import CslibFrontier.Foundations.MeasureTheory.Measure.FiniteNet
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Linarith

/-!
# Finite-net bounds for random operator norms

A single finite net of the Euclidean unit ball turns a uniform tail bound for the quadratic
forms of a random symmetric matrix into a tail bound for its operator norm. This probability
step is independent of the matrix's distribution and its entry representation.

## Main results

* `Cslib.Probability.PMF.toOuterMeasure_opNorm_gt_le_of_quadratic_tail`: the finite-net union bound.
-/

public section

namespace Cslib.Probability.PMF

/-- If every quadratic form on the unit ball has tail probability at most `b` at threshold `t`,
a symmetric operator exceeds `t / (1 - 2 / q)` with probability at most `(2 q + 1) ^ n * b`.
The finite net has radius `1 / q`, with `q > 2`. -/
theorem toOuterMeasure_opNorm_gt_le_of_quadratic_tail {Ω : Type*} {n : ℕ}
    (p : PMF Ω) (M : Ω → Matrix (Fin n) (Fin n) ℝ)
    (hsymm : ∀ ω, (Matrix.toEuclideanCLM (𝕜 := ℝ) (M ω)).toLinearMap.IsSymmetric)
    {q : ℕ} (hq : 2 < q) {t b : ℝ}
    (htail : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ 1 →
      (p.toOuterMeasure {ω | t ≤ |inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) (M ω) x) x|}).toReal
        ≤ b) :
    (p.toOuterMeasure {ω | t / (1 - 2 / (q : ℝ)) <
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M ω)‖}).toReal ≤ (2 * q + 1 : ℝ) ^ n * b := by
  classical
  rcases lt_or_ge t 0 with ht | ht
  · have h1 : 1 ≤ b := by
      have h0 := htail 0 (by simp)
      have huniv : {ω | t ≤ |inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) (M ω) 0) 0|} = Set.univ := by
        ext ω
        simp [ht.le]
      rw [huniv, PMF.toOuterMeasure_apply, Set.indicator_univ, p.tsum_coe,
        ENNReal.toReal_one] at h0
      exact h0
    have hprob : (p.toOuterMeasure {ω | t / (1 - 2 / (q : ℝ)) <
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (M ω)‖}).toReal ≤ 1 := by
      simpa only [ENNReal.toReal_one] using
        ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_le_one p _)
    have hpow : (1 : ℝ) ≤ (2 * q + 1 : ℝ) ^ n :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) q])
    nlinarith
  have hb : 0 ≤ b := ENNReal.toReal_nonneg.trans (htail 0 (by simp))
  obtain ⟨s, hcard, hs, hnet⟩ :=
    NormedSpace.exists_natInverseNet (EuclideanSpace ℝ (Fin n)) q (by omega)
  have hcard' : (s.card : ℝ) ≤ (2 * q + 1 : ℝ) ^ n := by
    have h : s.card ≤ (2 * q + 1) ^ n := by
      simpa only [finrank_euclideanSpace_fin] using hcard
    exact_mod_cast h
  have hq' : (2 : ℝ) < q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have hε : (1 : ℝ) / q < 1 / 2 := (div_lt_iff₀ hqpos).2 (by linarith)
  have hnet_le :=
    Cslib.ForMathlib.MeasureTheory.OuterMeasure.toReal_opNorm_gt_le_of_quadratic_sphere_net
      p.toOuterMeasure (toOuterMeasure_ne_top p _)
      (fun ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (M ω)) hsymm s hε ht
      (fun x hx => hnet x hx.le) fun y hy => htail y (hs y hy)
  rw [show (2 : ℝ) * ((1 : ℝ) / q) = 2 / (q : ℝ) by rw [mul_one_div]] at hnet_le
  exact hnet_le.trans (mul_le_mul_of_nonneg_right hcard' hb)

end Cslib.Probability.PMF
