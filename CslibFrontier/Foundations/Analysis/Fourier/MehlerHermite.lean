/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Fourier.MehlerPoly
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import CslibFrontier.Foundations.Probability.Gaussian.ExpSq
import CslibFrontier.Foundations.Probability.Gaussian.PolynomialDense
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Mehler Kernel Operator and Beckner's Theorem 2

This module completes Beckner's Theorem 2 ([Beckner1975], eqs. `[7]`–`[8]`, p. 638) by extending
the polynomial Mehler contraction `eLpNorm_mehlerOp_poly_le` from `MehlerPoly` via dense
polynomial approximation to the full `L^p` operator
`mehlerCLM : L^p(gaussianReal 0 1) →L[ℂ] L^q(gaussianReal 0 1)` (`1 < p ≤ 2`), and separately
proves a restricted pointwise integral version (`mehlerCLM_eq_mehlerOp_of_memLp_two` and
`eLpNorm_mehlerOp_le`) for `g ∈ L^2(gaussianReal 0 1)` and `1 < p < 2`.

## Main results

* `Cslib.ForMathlib.Analysis.Fourier.mehlerCLM`, `norm_mehlerCLM_le`, `mehlerCLM_poly`, and
  `eLpNorm_mehlerCLM_le`: the full `L^p` operator version of Beckner's Theorem 2, giving the
  contraction `L^p(gaussianReal 0 1) →L[ℂ] L^q(gaussianReal 0 1)` (`1 < p ≤ 2`) extending
  `mehlerOp (I * √(p - 1))` from polynomials.
* `Cslib.ForMathlib.Analysis.Fourier.mehlerCLM_eq_mehlerOp_of_memLp_two` and
  `eLpNorm_mehlerOp_le`: restricted pointwise integral version (`g ∈ L^2(gaussianReal 0 1)`,
  `1 < p < 2`, strictly stronger than `L^p` for `p < 2`), where the extension agrees a.e. with
  the pointwise Mehler integral `mehlerOp`.

## References

* [W. Beckner, *Inequalities in Fourier Analysis on $R^n$*][Beckner1975], Theorem 2,
  eqs. `[7]`–`[8]`, pp. 638–641.
-/

public section

open MeasureTheory Complex Real ProbabilityTheory Filter
open scoped ENNReal Finset NNReal Polynomial Topology

namespace Cslib.ForMathlib.Analysis.Fourier

section MehlerExtension

private noncomputable def toPoly1 : MvPolynomial (Fin 1) ℝ →+* ℝ[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X)

private lemma eval_toPoly1 (q : MvPolynomial (Fin 1) ℝ) (y : ℝ) :
    (toPoly1 q).eval y = MvPolynomial.eval (fun _ => y) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [toPoly1]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.eval_mul, MvPolynomial.eval_X, hp]
    simp [toPoly1]

private noncomputable def ofRealPoly (q : ℝ[X]) : ℂ[X] :=
  q.map Complex.ofRealHom

@[simp]
private lemma eval_ofRealPoly (q : ℝ[X]) (y : ℝ) :
    (ofRealPoly q).eval (y : ℂ) = ((q.eval y : ℝ) : ℂ) := by
  simp [ofRealPoly, Polynomial.eval_eq_sum_range]

/-- Linear map from complex polynomials into `L^p(gaussianReal 0 1)` for `1 ≤ p`. -/
noncomputable def polyToLpLM (p : ℝ) (hp1 : 1 ≤ p) :
    ℂ[X] →ₗ[ℂ] Lp ℂ (ENNReal.ofReal p) (gaussianReal 0 1) where
  toFun P := (memLp_poly_gaussianReal P (by positivity)).toLp (fun y : ℝ => P.eval (y : ℂ))
  map_add' P Q := by
    apply Lp.ext
    filter_upwards [(memLp_poly_gaussianReal (P + Q) (by positivity)).coeFn_toLp,
      Lp.coeFn_add ((memLp_poly_gaussianReal P (by positivity)).toLp (fun y : ℝ => P.eval (y : ℂ)))
        ((memLp_poly_gaussianReal Q (by positivity)).toLp (fun y : ℝ => Q.eval (y : ℂ))),
      (memLp_poly_gaussianReal P (by positivity)).coeFn_toLp,
      (memLp_poly_gaussianReal Q (by positivity)).coeFn_toLp] with x h1 h2 h3 h4
    rw [h2, Pi.add_apply, h1, h3, h4]
    simp
  map_smul' c P := by
    apply Lp.ext
    filter_upwards [(memLp_poly_gaussianReal (c • P) (by positivity)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_poly_gaussianReal P (by positivity)).toLp
        (fun y : ℝ => P.eval (y : ℂ))),
      (memLp_poly_gaussianReal P (by positivity)).coeFn_toLp] with x h1 h2 h3
    dsimp only [RingHom.id_apply]
    rw [h2, Pi.smul_apply, smul_eq_mul, h1, h3]
    simp

/-- The `L^p(gaussianReal 0 1)` class `polyToLpLM p hp1 P` agrees a.e. with polynomial
evaluation. -/
theorem coeFn_polyToLpLM {p : ℝ} (hp1 : 1 ≤ p) (P : ℂ[X]) :
    (polyToLpLM p hp1 P : ℝ → ℂ) =ᵐ[gaussianReal 0 1] fun y : ℝ => P.eval (y : ℂ) :=
  (memLp_poly_gaussianReal P (by positivity)).coeFn_toLp

private lemma dense_real_poly_two (f : ℝ → ℝ) (hf : MemLp f 2 (gaussianReal 0 1)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ P : ℝ[X], eLpNorm (f - fun x : ℝ => P.eval x) 2 (gaussianReal 0 1) < ENNReal.ofReal ε := by
  let e₁ : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have hmp : MeasurePreserving e₁
      (Measure.pi fun _ : Fin 1 => gaussianReal 0 1) (gaussianReal 0 1) :=
    measurePreserving_piUnique (fun _ : Fin 1 => gaussianReal 0 1)
  have hf_pi : MemLp (f ∘ e₁) 2 (Measure.pi fun _ : Fin 1 => gaussianReal 0 1) :=
    hf.comp_measurePreserving hmp
  obtain ⟨q, hq⟩ := ProbabilityTheory.exists_eLpNorm_sub_eval_lt_pi_gaussianReal hf_pi
    (ENNReal.ofReal_pos.2 hε)
  refine ⟨toPoly1 q, ?_⟩
  have hcomp :
      ((f - fun x : ℝ => (toPoly1 q).eval x) ∘ e₁) =
        (f ∘ e₁) - fun z : Fin 1 → ℝ => MvPolynomial.eval z q := by
    ext z
    simp only [Pi.sub_apply, Function.comp_apply]
    have hz : (fun _ : Fin 1 => e₁ z) = z := funext fun i => by
      have hi : i = default := Fin.eq_zero i
      simp [e₁, hi]
    rw [eval_toPoly1, hz]
  have hae : AEStronglyMeasurable (f - fun x : ℝ => (toPoly1 q).eval x) (gaussianReal 0 1) :=
    hf.aestronglyMeasurable.sub (toPoly1 q).continuous.aestronglyMeasurable
  rw [← eLpNorm_comp_measurePreserving hae hmp, hcomp]
  exact hq

private lemma coeFn_sub_polyToLpLM {p : ℝ} (hp1 : 1 ≤ p)
    (g : Lp ℂ (ENNReal.ofReal p) (gaussianReal 0 1)) (P : ℂ[X]) :
    ⇑(g - polyToLpLM p hp1 P) =ᵐ[gaussianReal 0 1] fun z : ℝ => g z - P.eval (z : ℂ) := by
  filter_upwards [Lp.coeFn_sub g (polyToLpLM p hp1 P), coeFn_polyToLpLM hp1 P] with z h1 h2
  rw [h1, Pi.sub_apply, h2]

private lemma eLpNorm_poly_sub_simpleFunc_lt {p : ℝ}
    (s : Lp.simpleFunc ℂ (ENNReal.ofReal p) (gaussianReal 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℂ[X],
      eLpNorm ((s : ℝ → ℂ) - fun z : ℝ => P.eval (z : ℂ)) 2 (gaussianReal 0 1) <
        ENNReal.ofReal ε := by
  let s' := Lp.simpleFunc.toSimpleFunc s
  let C : ℝ := (s'.range.sup (fun z : ℂ => ‖z‖₊) : ℝ≥0)
  have hmem_part (f : ℂ → ℝ) (hf_m : Measurable f) (hf_le : ∀ z, |f z| ≤ ‖z‖) :
      MemLp (fun x => f (s' x)) 2 (gaussianReal 0 1) :=
    MemLp.of_bound (hf_m.comp s'.measurable).aestronglyMeasurable C <| .of_forall fun x =>
      (hf_le _).trans <| NNReal.coe_le_coe.2 <|
        Finset.le_sup (f := fun z : ℂ => ‖z‖₊) (SimpleFunc.mem_range_self s' x)
  obtain ⟨q_re, hq_re⟩ := dense_real_poly_two _
    (hmem_part Complex.re Complex.continuous_re.measurable Complex.abs_re_le_norm) (half_pos hε)
  obtain ⟨q_im, hq_im⟩ := dense_real_poly_two _
    (hmem_part Complex.im Complex.continuous_im.measurable Complex.abs_im_le_norm) (half_pos hε)
  let P : ℂ[X] := ofRealPoly q_re + Polynomial.C I * ofRealPoly q_im
  refine ⟨P, ?_⟩
  have hsplit : ((s : ℝ → ℂ) - fun z : ℝ => P.eval (z : ℂ)) =ᵐ[gaussianReal 0 1]
      (fun z : ℝ => (((s' z).re - q_re.eval z : ℝ) : ℂ)) +
        (fun z : ℝ => I * (((s' z).im - q_im.eval z : ℝ) : ℂ)) :=
    (Lp.simpleFunc.toSimpleFunc_eq_toFun s).symm.mono fun z hz => by
      apply Complex.ext <;> simp [P, hz, s']
  rw [eLpNorm_congr_ae hsplit]
  refine (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans_lt ?_
  have hbd (c : ℂ) (hc : ‖c‖ = 1) (g : ℂ → ℝ) (hg : Measurable g) (q : ℝ[X])
      (hq : eLpNorm ((fun z => g (s' z)) - fun z => q.eval z) 2 (gaussianReal 0 1) <
        ENNReal.ofReal (ε / 2)) :
      eLpNorm (fun z : ℝ => c * ((g (s' z) - q.eval z : ℝ) : ℂ)) 2 (gaussianReal 0 1) <
        ENNReal.ofReal (ε / 2) :=
    (eLpNorm_mono (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
      ((hg.comp s'.measurable).sub q.continuous.measurable))).aestronglyMeasurable
      fun z => by
        simp only [Pi.mul_apply, Function.comp_apply, Pi.sub_apply, norm_mul, hc, one_mul,
          Complex.norm_real, le_rfl]).trans_lt hq
  calc _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
        ENNReal.add_lt_add
          (by simpa using hbd 1 norm_one _ Complex.continuous_re.measurable _ hq_re)
          (hbd I Complex.norm_I _ Complex.continuous_im.measurable _ hq_im)
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- Metric form of `dense_polyToLpLM`: every `f ∈ L^p(gaussianReal 0 1)` with `1 ≤ p ≤ 2` is
`ε`-close to the image of a polynomial. -/
private lemma exists_polyToLpLM_dist_lt {p : ℝ} (hp2 : p ≤ 2)
    [Fact (1 ≤ ENNReal.ofReal p)] (f : Lp ℂ (ENNReal.ofReal p) (gaussianReal 0 1))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ P : ℂ[X], ‖f - polyToLpLM p (by simpa using (Fact.out : 1 ≤ ENNReal.ofReal p)) P‖ < ε := by
  have hp1 : 1 ≤ p := by simpa using (Fact.out : 1 ≤ ENNReal.ofReal p)
  obtain ⟨s, hs⟩ := Metric.denseRange_iff.1
    (Lp.simpleFunc.denseRange (E := ℂ) (p := ENNReal.ofReal p) (μ := gaussianReal 0 1)
      ENNReal.ofReal_ne_top) f (ε / 2) (half_pos hε)
  obtain ⟨P, hP⟩ := eLpNorm_poly_sub_simpleFunc_lt s (half_pos hε)
  refine ⟨P, ?_⟩
  have hle : eLpNorm ⇑((s : Lp ℂ (ENNReal.ofReal p) (gaussianReal 0 1)) - polyToLpLM p hp1 P)
      (ENNReal.ofReal p) (gaussianReal 0 1) < ENNReal.ofReal (ε / 2) :=
    ((eLpNorm_congr_ae (coeFn_sub_polyToLpLM hp1 s P)).le.trans
      (eLpNorm_le_eLpNorm_of_exponent_le (by simpa using ENNReal.ofReal_le_ofReal hp2))).trans_lt hP
  have hsp : ‖(s : Lp ℂ (ENNReal.ofReal p) (gaussianReal 0 1)) - polyToLpLM p hp1 P‖ < ε / 2 := by
    rw [Lp.norm_def]
    ennreal_to_real using hle
  rw [← dist_eq_norm] at hsp ⊢
  linarith [dist_triangle f (s : Lp ℂ (ENNReal.ofReal p) (gaussianReal 0 1)) (polyToLpLM p hp1 P)]

/-- Complex polynomials are dense in `L^p(gaussianReal 0 1)` for `1 ≤ p ≤ 2`. -/
private theorem dense_polyToLpLM {p : ℝ} (hp2 : p ≤ 2)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    DenseRange (polyToLpLM p (by simpa using (Fact.out : 1 ≤ ENNReal.ofReal p))) :=
  Metric.denseRange_iff.2 fun f ε hε => by
    simpa [dist_eq_norm] using exists_polyToLpLM_dist_lt hp2 f ε hε

/-- The complex Mehler operator at `ω = i √(p - 1)` maps every polynomial into
`L^q(gaussianReal 0 1)` for all `0 < q`, since it maps polynomials to polynomials. -/
private lemma memLp_mehlerOp_poly (p : ℝ) {q : ℝ} (hq : 0 < q) (P : ℂ[X]) :
    MemLp (mehlerOp (I * ↑(√(p - 1))) (fun y : ℝ => P.eval (y : ℂ)))
      (ENNReal.ofReal q) (gaussianReal 0 1) := by
  obtain ⟨c, hc⟩ := exists_hermite_coeff P
  set d := P.natDegree
  set ω := I * (√(p - 1) : ℂ)
  set Q_herm : ℂ[X] := ∑ m ∈ Finset.range (d + 1),
    Polynomial.C (ω ^ m * c m) * (Polynomial.hermite m).map (Int.castRingHom ℂ)
  have hP : (fun y : ℝ => P.eval (y : ℂ)) = fun y : ℝ =>
      (∑ m ∈ Finset.range (d + 1),
        Polynomial.C (c m) * (Polynomial.hermite m).map (Int.castRingHom ℂ)).eval (y : ℂ) := by
    ext y; simp [Polynomial.eval_finsetSum, hc]
  have hQ : mehlerOp ω (fun y : ℝ => P.eval (y : ℂ)) = fun x : ℝ => Q_herm.eval (x : ℂ) := by
    ext x; rw [hP]; exact mehlerOp_hermite_sum (√(p - 1)) x d c
  rw [hQ]
  exact memLp_poly_gaussianReal Q_herm hq

private noncomputable def mehlerPolyLp {p q : ℝ}
    (hpq : Real.HolderConjugate p q) (P : ℂ[X]) :
    Lp ℂ (ENNReal.ofReal q) (gaussianReal 0 1) :=
  (memLp_mehlerOp_poly p hpq.symm.pos P).toLp _

private noncomputable def mehlerPolyToLpLM {p q : ℝ}
    (hpq : Real.HolderConjugate p q) :
    ℂ[X] →ₗ[ℂ] Lp ℂ (ENNReal.ofReal q) (gaussianReal 0 1) where
  toFun := mehlerPolyLp hpq
  map_add' P Q := by
    apply Lp.ext
    filter_upwards [(memLp_mehlerOp_poly p hpq.symm.pos (P + Q)).coeFn_toLp,
      Lp.coeFn_add (mehlerPolyLp hpq P) (mehlerPolyLp hpq Q),
      (memLp_mehlerOp_poly p hpq.symm.pos P).coeFn_toLp,
      (memLp_mehlerOp_poly p hpq.symm.pos Q).coeFn_toLp] with x h1 h2 h3 h4
    rw [h2, Pi.add_apply]
    dsimp only [mehlerPolyLp]
    rw [h1, h3, h4]
    simpa using mehlerOp_add_poly (√(p - 1)) x P Q
  map_smul' c P := by
    apply Lp.ext
    filter_upwards [(memLp_mehlerOp_poly p hpq.symm.pos (c • P)).coeFn_toLp,
      Lp.coeFn_smul c (mehlerPolyLp hpq P),
      (memLp_mehlerOp_poly p hpq.symm.pos P).coeFn_toLp] with x h1 h2 h3
    dsimp only [RingHom.id_apply]
    rw [h2, Pi.smul_apply, smul_eq_mul]
    dsimp only [mehlerPolyLp]
    rw [h1, h3]
    exact mehlerOp_smul_poly (√(p - 1)) x c P

/-- Continuous extension of the Mehler operator `mehlerOp (I * √(p - 1))` from polynomials to
`L^p(gaussianReal 0 1) →L[ℂ] L^q(gaussianReal 0 1)` for `1 < p ≤ 2` and Hölder conjugate `q`. -/
noncomputable def mehlerCLM {p q : ℝ} (hpq : Real.HolderConjugate p q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] :
    Lp ℂ (ENNReal.ofReal p) (gaussianReal 0 1) →L[ℂ]
      Lp ℂ (ENNReal.ofReal q) (gaussianReal 0 1) :=
  (mehlerPolyToLpLM hpq).extendOfNorm (polyToLpLM p hpq.lt.le)

private lemma mehlerPolyToLpLM_norm_le {p q : ℝ} (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q) (P : ℂ[X]) :
    ‖mehlerPolyToLpLM hpq P‖ ≤ 1 * ‖polyToLpLM p hpq.lt.le P‖ := by
  rw [one_mul, Lp.norm_def, Lp.norm_def]
  have hL :
      eLpNorm ((mehlerPolyToLpLM hpq P : Lp ℂ (ENNReal.ofReal q) (gaussianReal 0 1)) : ℝ → ℂ)
          (ENNReal.ofReal q) (gaussianReal 0 1) =
        eLpNorm (mehlerOp (I * ↑(√(p - 1))) (fun y : ℝ => P.eval (y : ℂ)))
          (ENNReal.ofReal q) (gaussianReal 0 1) :=
    eLpNorm_congr_ae (memLp_mehlerOp_poly p hpq.symm.pos P).coeFn_toLp
  have hR :
      eLpNorm ((polyToLpLM p hpq.lt.le P : Lp ℂ (ENNReal.ofReal p) (gaussianReal 0 1)) : ℝ → ℂ)
          (ENNReal.ofReal p) (gaussianReal 0 1) =
        eLpNorm (fun y : ℝ => P.eval (y : ℂ)) (ENNReal.ofReal p) (gaussianReal 0 1) :=
    eLpNorm_congr_ae (coeFn_polyToLpLM hpq.lt.le P)
  rw [hL, hR]
  have hlt : eLpNorm (fun y : ℝ => P.eval (y : ℂ)) (ENNReal.ofReal p) (gaussianReal 0 1) ≠ ∞ :=
    (memLp_poly_gaussianReal P hpq.pos).eLpNorm_lt_top.ne
  exact ENNReal.toReal_mono hlt (eLpNorm_mehlerOp_poly_le hp2 hpq P)

/-- **Beckner's Theorem 2 (operator norm bound)** ([Beckner1975], eqs. `[7]`–`[8]`):
`‖mehlerCLM‖ ≤ 1` from `L^p(gaussianReal 0 1)` to `L^q(gaussianReal 0 1)` for `1 < p ≤ 2`. -/
theorem norm_mehlerCLM_le {p q : ℝ} (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] :
    ‖mehlerCLM hpq‖ ≤ 1 :=
  (mehlerPolyToLpLM hpq).opNorm_extendOfNorm_le (dense_polyToLpLM hp2) zero_le_one
    (mehlerPolyToLpLM_norm_le hp2 hpq)

/-- `mehlerCLM` agrees a.e. with `mehlerOp (I * √(p - 1))` on complex polynomials. -/
theorem mehlerCLM_poly {p q : ℝ} (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] (P : ℂ[X]) :
    (mehlerCLM hpq (polyToLpLM p hpq.lt.le P) : ℝ → ℂ) =ᵐ[gaussianReal 0 1]
      mehlerOp (I * ↑(√(p - 1))) (fun y : ℝ => P.eval (y : ℂ)) := by
  have heq : mehlerCLM hpq (polyToLpLM p hpq.lt.le P) = mehlerPolyToLpLM hpq P :=
    (mehlerPolyToLpLM hpq).extendOfNorm_eq (dense_polyToLpLM hp2)
      ⟨1, mehlerPolyToLpLM_norm_le hp2 hpq⟩ P
  rw [heq]
  exact (memLp_mehlerOp_poly p hpq.symm.pos P).coeFn_toLp

/-- `eLpNorm` form of `norm_mehlerCLM_le` on `Lp ℂ (ENNReal.ofReal p) (gaussianReal 0 1)`. -/
theorem eLpNorm_mehlerCLM_le {p q : ℝ} (hp2 : p ≤ 2)
    (hpq : Real.HolderConjugate p q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (f : Lp ℂ (ENNReal.ofReal p) (gaussianReal 0 1)) :
    eLpNorm (mehlerCLM hpq f : ℝ → ℂ) (ENNReal.ofReal q) (gaussianReal 0 1) ≤
      eLpNorm (f : ℝ → ℂ) (ENNReal.ofReal p) (gaussianReal 0 1) := by
  have hnorm : ‖mehlerCLM hpq f‖ ≤ ‖f‖ :=
    (mehlerCLM hpq).le_opNorm f |>.trans (mul_le_of_le_one_left (norm_nonneg f)
      (norm_mehlerCLM_le hp2 hpq))
  rw [Lp.norm_def, Lp.norm_def] at hnorm
  exact (ENNReal.toReal_le_toReal (Lp.eLpNorm_lt_top _).ne (Lp.eLpNorm_lt_top _).ne).1 hnorm

private lemma memLp_mehlerKernel_two {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (x : ℝ) :
    MemLp (mehlerKernel (I * ↑(√(p - 1))) x) 2 (gaussianReal 0 1) := by
  have hp0 : 0 < p := by linarith
  have h1r : 1 + √(p - 1) ^ 2 = p := by rw [Real.sq_sqrt (by linarith)]; ring
  have hmeas : Measurable (mehlerKernel (I * ↑(√(p - 1))) x) := by
    rw [show mehlerKernel (I * ↑(√(p - 1))) x = fun y : ℝ => _ from funext (mehlerKernel_apply _ x)]
    fun_prop
  have hc : ((p - 1) / p) * ((1 : ℝ≥0) : ℝ) < 1 / 2 := by
    rw [NNReal.coe_one, mul_one, div_lt_div_iff₀ hp0 (by norm_num)]; linarith
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
  refine ((integrable_exp_mul_sq_gaussianReal hc).const_mul
    (p⁻¹ * Real.exp ((p - 1) / p * x ^ 2))).congr <| .of_forall fun y => ?_
  have hnorm := norm_mehlerKernel_mul_gaussian (√(p - 1)) x y
  rw [h1r, Real.sq_sqrt (by linarith), Complex.norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 y), gaussianPDFReal_def] at hnorm
  simp only [NNReal.coe_one, mul_one, sub_zero] at hnorm
  have hmul : (√(2 * π))⁻¹ * Real.exp (-y ^ 2 / 2) * ‖mehlerKernel (I * ↑(√(p - 1))) x y‖ =
      (√(2 * π))⁻¹ * Real.exp (-y ^ 2 / 2) * ((√p)⁻¹ * Real.exp ((p - 1) * x ^ 2 / (2 * p)) *
        Real.exp ((p - 1) / (2 * p) * y ^ 2)) := by
    rw [mul_comm _ ‖_‖, hnorm, mul_inv,
      show -(2 * p)⁻¹ * y ^ 2 = -y ^ 2 / 2 + (p - 1) / (2 * p) * y ^ 2 by
        field_simp [hp0.ne']; ring, Real.exp_add]; ring
  dsimp only
  rw [mul_left_cancel₀ (mul_ne_zero (inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne')
    (Real.exp_pos _).ne') hmul, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hp0.le,
    ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, Nat.cast_ofNat,
    show 2 * ((p - 1) * x ^ 2 / (2 * p)) = (p - 1) / p * x ^ 2 by ring,
    show 2 * ((p - 1) / (2 * p) * y ^ 2) = (p - 1) / p * y ^ 2 by ring]

private lemma tendsto_mehlerOp_poly_of_memLp_two {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {f : ℝ → ℂ} (hf : MemLp f 2 (gaussianReal 0 1)) (P : ℕ → ℂ[X])
    (hP : Tendsto
      (fun n => (eLpNorm ((fun y : ℝ => (P n).eval (y : ℂ)) - f) 2 (gaussianReal 0 1)).toReal)
      atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun n => mehlerOp (I * ↑(√(p - 1))) (fun y : ℝ => (P n).eval (y : ℂ)) x)
      atTop (𝓝 (mehlerOp (I * ↑(√(p - 1))) f x)) := by
  have hk := memLp_mehlerKernel_two hp1 hp2 x
  have heLp {g : ℝ → ℂ} (hg : MemLp g 2 (gaussianReal 0 1)) :
      (∫ y, ‖g y‖ ^ (2 : ℝ) ∂gaussianReal 0 1) ^ (1 / 2 : ℝ) =
        (eLpNorm g 2 (gaussianReal 0 1)).toReal := by
    rw [hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top, one_div]
    ennreal_to_real
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let C : ℝ := (eLpNorm (mehlerKernel (I * ↑(√(p - 1))) x) 2 (gaussianReal 0 1)).toReal
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using hP.const_mul C)
  have hPn2 : MemLp (fun y : ℝ => (P n).eval (y : ℂ)) 2 (gaussianReal 0 1) := by
    simpa using memLp_poly_gaussianReal (P n) (r := 2) (by norm_num)
  rw [mehlerOp_apply, mehlerOp_apply, ← integral_sub
    (show Integrable (fun y => mehlerKernel (I * ↑(√(p - 1))) x y * (P n).eval (y : ℂ))
      (gaussianReal 0 1) from hk.integrable_mul hPn2)
    (show Integrable (fun y => mehlerKernel (I * ↑(√(p - 1))) x y * f y) (gaussianReal 0 1)
      from hk.integrable_mul hf)]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := fun y => ‖mehlerKernel (I * ↑(√(p - 1))) x y‖)
    (g := fun y => ‖((fun y : ℝ => (P n).eval (y : ℂ)) - f) y‖)
    (.of_forall fun _ => norm_nonneg _) (.of_forall fun _ => norm_nonneg _)
    (by simpa using hk.norm) (by simpa using (hPn2.sub hf).norm)
  simp_rw [Pi.sub_apply, ← Complex.norm_mul, mul_sub] at hcs
  exact hcs.trans_eq (by
    rw [heLp hk, heLp (g := fun y : ℝ => (P n).eval (y : ℂ) - f y) (hPn2.sub hf)]
    rfl)

/-- **Beckner's Theorem 2 (restricted pointwise integral identification)**: for
`f ∈ L^2(gaussianReal 0 1)` with `1 < p < 2` (a strictly stronger hypothesis than
`L^p(gaussianReal 0 1)`), `mehlerCLM` agrees a.e. with the pointwise integral
`mehlerOp (I * √(p - 1))`. Full `L^p` (`1 < p ≤ 2`) Theorem 2 attribution belongs to
`norm_mehlerCLM_le` / `mehlerCLM_poly`. -/
theorem mehlerCLM_eq_mehlerOp_of_memLp_two {p q : ℝ} (hp2 : p < 2)
    (hpq : Real.HolderConjugate p q)
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    {f : ℝ → ℂ} (hf : MemLp f 2 (gaussianReal 0 1)) :
    (mehlerCLM hpq
        ((hf.mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hp2.le)).toLp f) : ℝ → ℂ)
      =ᵐ[gaussianReal 0 1] mehlerOp (I * ↑(√(p - 1))) f := by
  have : Fact (1 ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
  let hf2 : MemLp f (ENNReal.ofReal 2) (gaussianReal 0 1) := hf.mono_exponent (by norm_num)
  let hfp : MemLp f (ENNReal.ofReal p) (gaussianReal 0 1) :=
    hf.mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hp2.le)
  obtain ⟨g, hg, hgt⟩ := mem_closure_iff_seq_limit.1
    (dense_polyToLpLM (p := 2) le_rfl (hf2.toLp f))
  choose P hP using hg
  have ht2 : Tendsto (fun n => ‖polyToLpLM 2 (by norm_num) (P n) - hf2.toLp f‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 (by simpa only [hP] using hgt)
  have hae_sub {r : ℝ} (hr1 : 1 ≤ r) [Fact (1 ≤ ENNReal.ofReal r)]
      (hfr : MemLp f (ENNReal.ofReal r) (gaussianReal 0 1)) (n : ℕ) :
      ⇑(polyToLpLM r hr1 (P n) - hfr.toLp f) =ᵐ[gaussianReal 0 1]
        (fun y : ℝ => (P n).eval (y : ℂ)) - f := by
    filter_upwards [Lp.coeFn_sub (polyToLpLM r hr1 (P n)) (hfr.toLp f),
      coeFn_polyToLpLM hr1 (P n), hfr.coeFn_toLp] with y h1 h2 h3
    rw [h1, Pi.sub_apply, Pi.sub_apply, h2, h3]
  have hnorm_le (n : ℕ) : ‖polyToLpLM p hpq.lt.le (P n) - hfp.toLp f‖ ≤
      ‖polyToLpLM 2 (by norm_num) (P n) - hf2.toLp f‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hae_sub hpq.lt.le hfp n)]
    refine ENNReal.toReal_mono (Lp.eLpNorm_lt_top _).ne ?_
    exact (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hp2.le)).trans_eq
      (eLpNorm_congr_ae (hae_sub (by norm_num) hf2 n)).symm
  have ht_fp : Tendsto (fun n => polyToLpLM p hpq.lt.le (P n)) atTop (𝓝 (hfp.toLp f)) :=
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) hnorm_le ht2)
  have ht_T : Tendsto (fun n => eLpNorm
      ((mehlerCLM hpq (polyToLpLM p hpq.lt.le (P n)) : ℝ → ℂ) -
        (mehlerCLM hpq (hfp.toLp f) : ℝ → ℂ)) (ENNReal.ofReal q) (gaussianReal 0 1)) atTop
      (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1
      (((mehlerCLM hpq).continuous.tendsto _).comp ht_fp)
  obtain ⟨ns, hns, h_ae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (ENNReal.ofReal_pos.2 hpq.symm.pos).ne' ht_T).exists_seq_tendsto_ae
  filter_upwards [h_ae, ae_all_iff.2 fun n => mehlerCLM_poly hp2.le hpq (P n)] with x hx hp
  rw [show (fun i => (mehlerCLM hpq (polyToLpLM p hpq.lt.le (P (ns i))) : ℝ → ℂ) x) =
    fun i => mehlerOp (I * ↑(√(p - 1))) (fun y : ℝ => (P (ns i)).eval (y : ℂ)) x from
      funext fun i => hp (ns i)] at hx
  exact tendsto_nhds_unique hx
    ((tendsto_mehlerOp_poly_of_memLp_two hpq.lt hp2 hf P (by
      convert ht2 using 2 with n
      rw [Lp.norm_def, eLpNorm_congr_ae (hae_sub (by norm_num) hf2 n), ENNReal.ofReal_ofNat])
      x).comp hns.tendsto_atTop)

/-- **Beckner's Theorem 2 (restricted pointwise integral version)** ([Beckner1975],
eqs. `[7]`–`[8]`): for `1 < p < 2` with Hölder conjugate `q` and `f ∈ L^2(gaussianReal 0 1)`
(strictly stronger than `L^p(gaussianReal 0 1)`), the pointwise integral
`mehlerOp (I * √(p - 1)) f` satisfies
`‖mehlerOp (I * √(p - 1)) f‖_{L^q(γ)} ≤ ‖f‖_{L^p(γ)}`. For the full `L^p(γ)` (`1 < p ≤ 2`)
operator version of Theorem 2, see `norm_mehlerCLM_le` and `mehlerCLM_poly`. -/
theorem eLpNorm_mehlerOp_le {p q : ℝ} (hp2 : p < 2)
    (hpq : Real.HolderConjugate p q) {f : ℝ → ℂ} (hf : MemLp f 2 (gaussianReal 0 1)) :
    eLpNorm (mehlerOp (I * ↑(√(p - 1))) f) (ENNReal.ofReal q) (gaussianReal 0 1) ≤
      eLpNorm f (ENNReal.ofReal p) (gaussianReal 0 1) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hpq.lt.le⟩
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hpq.symm.lt.le⟩
  have hp_mem : MemLp f (ENNReal.ofReal p) (gaussianReal 0 1) :=
    hf.mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hp2.le)
  have h_eq := mehlerCLM_eq_mehlerOp_of_memLp_two hp2 hpq hf
  calc
    eLpNorm (mehlerOp (I * ↑(√(p - 1))) f) (ENNReal.ofReal q) (gaussianReal 0 1)
      = eLpNorm (mehlerCLM hpq (hp_mem.toLp f) : ℝ → ℂ)
          (ENNReal.ofReal q) (gaussianReal 0 1) :=
        eLpNorm_congr_ae h_eq.symm
    _ ≤ eLpNorm (hp_mem.toLp f : ℝ → ℂ) (ENNReal.ofReal p) (gaussianReal 0 1) :=
        eLpNorm_mehlerCLM_le hp2.le hpq (hp_mem.toLp f)
    _ = eLpNorm f (ENNReal.ofReal p) (gaussianReal 0 1) := eLpNorm_congr_ae hp_mem.coeFn_toLp

end MehlerExtension

end Cslib.ForMathlib.Analysis.Fourier

end
