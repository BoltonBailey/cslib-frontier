/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.Defs
public import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.FirstErrorless
public import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.Kernel
public import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.Quality

import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.ReductionHelpers
import CslibFrontier.Foundations.MeasureTheory.Measure.ProdMap
import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Map
import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Prod
import CslibFrontier.Foundations.Probability.Gaussian.Measure
import CslibFrontier.Foundations.Probability.Gaussian.PeikertCoupling
import CslibFrontier.Foundations.Probability.Gaussian.PeikertSample

/-!
# Extended LWE Real-Distribution Reduction (Internal)

Total-variation bound between the pushed-forward real `FirstErrorless` distribution under
`extLWERedKernel` and `extLWERealSample`.

## Main results

* `Cslib.Crypto.LWE.ExtendedLWE.tvDist_extLWERedKernel_real_le`: bounds the total-variation
  distance between `(extLWERedKernel q z ξ α U hs_p) ∘ₘ (firstErrorlessRealVec ...)` and
  `extLWERealSample` by `4 * ε`.

## References

* [Z. Brakerski, A. Langlois, C. Peikert, O. Regev, and D. Stehlé, *Classical Hardness of
  Learning with Errors*][BrakerskiLangloisPeikertRegevStehle2013], Section 4.2 (Lemma 4.7 proof,
  pp. 15–16 of arXiv:1306.0281v1).
-/

open scoped Matrix Matrix.Norms.L2Operator BigOperators
open ProbabilityTheory MeasureTheory
open Cslib.Crypto.LWE.ModulusSwitch
open Cslib.Crypto.SIS.MR07
open Cslib.ForMathlib.MeasureTheory
open Cslib.ForMathlib.ProbabilityTheory
open Cslib.ForMathlib.ZLattice

namespace Cslib.Crypto.LWE.ExtendedLWE

public section
/-! ## Section 3: Real `FirstErrorless` Pushforward and TV Bound -/

/-- Pushforward of `firstErrorlessRealVec` along `extLWERedKernel` matches
`gaussianAddDiscreteMeasure` with radial parameter `ξ * α` and inner parameter `s_p`. -/
private lemma extLWERedKernel_comp_firstErrorlessRealVec {n m q : ℕ} [NeZero q] [NeZero m]
    (s : Fin n → ZMod q) {z : Fin m → ℤ} {ξ α s_p : ℝ} (hξ : 0 < ξ) (hα : 0 < α)
    (hs_p : 0 < s_p) (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U) :
    (extLWERedKernel q z ξ α U hs_p) ∘ₘ (firstErrorlessRealVec m q s (torusGaussian α)) =
      (((Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure).prod
        (gaussianAddDiscreteMeasure (gridLattice m q) (ξ * α) s_p hs_p)).map
        fun p =>
          (fun i => (p.fst i, p.fst i ⬝ᵥ s + gridMod q p.snd.val i), extHint q z p.snd.val) := by
  let μ_a := (Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure
  let μ_g := Measure.pi fun _ : Fin (m - 1) => gaussianReal 0 (α ^ 2 / (2 * Real.pi)).toNNReal
  let ν_f := gaussianVec (sigmaF ξ α U)
  have _ : IsProbabilityMeasure ν_f := isProbabilityMeasure_gaussianVec (sigmaF ξ α U)
  let Φ_fe : (Fin m → Fin n → ZMod q) × (Fin (m - 1) → ℝ) →
      Fin m → (Fin n → ZMod q) × UnitAddCircle :=
    fun p j => (p.fst j, ZMod.toAddCircle (p.fst j ⬝ᵥ s) +
      if hj : j.val = 0 then 0 else ((p.snd ⟨j.val - 1, by omega⟩ : ℝ) : UnitAddCircle))
  let F : (Fin m → Fin n → ZMod q) × ↥(gridLattice m q) →
      (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ :=
    fun p => (fun i => (p.fst i, p.fst i ⬝ᵥ s + gridMod q p.snd.val i), extHint q z p.snd.val)
  let ν_cont : Measure (EuclideanSpace ℝ (Fin m)) := continuousGaussianMeasure (ξ * α)
  have _ : IsProbabilityMeasure ν_cont :=
    ProbabilityTheory.isProbabilityMeasure_gaussianWeight (ξ * α) (mul_pos hξ hα)
  have hmap : (Measure.map Φ_fe (μ_a.prod μ_g)).prod ν_f =
      (μ_a.prod (μ_g.prod ν_f)).map fun p => (Φ_fe (p.fst, p.snd.fst), p.snd.snd) := by
    rw [← Measure.prodAssoc_prod, Measure.map_map (by fun_prop : Measurable fun p :
        (Fin m → Fin n → ZMod q) × ((Fin (m - 1) → ℝ) × (Fin m → ℝ)) =>
        (Φ_fe (p.fst, p.snd.fst), p.snd.snd)) MeasurableEquiv.prodAssoc.measurable,
      ← Measure.map_id (μ := (Measure.map Φ_fe (μ_a.prod μ_g)).prod ν_f)]
    exact Measure.map_map_prod_left (μ_a.prod μ_g) ν_f (by fun_prop) measurable_id
  rw [extLWERedKernel_bind_eq, firstErrorlessRealVec_eq_map s α, hmap,
    Measure.bind_map (by fun_prop) (measurable_extLWERedStep q z U hs_p).aemeasurable]
  have hinner (a' : Fin m → Fin n → ZMod q) (gf : (Fin (m - 1) → ℝ) × (Fin m → ℝ)) :
      extLWERedStep q z U hs_p (Φ_fe (a', gf.fst), gf.snd) =
        ((ZLattice.discreteGaussian (gridLattice m q) s_p hs_p
          (WithLp.toLp 2 ((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ gf.fst +
            gf.snd))).toMeasure).map
          fun y => F (fun i => ∑ j, (U i j : ZMod q) • a' j, y) := by
    have hb : (U.map (Int.cast : ℤ → ZMod q)) *ᵥ (fun j => a' j ⬝ᵥ s) =
        fun k => (∑ j, (U k j : ZMod q) • a' j) ⬝ᵥ s := by
      ext k
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simpa only [F, Φ_fe, zero_add] using
      extLWERedStep_eq_discreteGaussian_map q hs_p hU (Φ_fe (a', gf.fst))
        (fun j => a' j ⬝ᵥ s) (fun k => (∑ j, (U k j : ZMod q) • a' j) ⬝ᵥ s) hb 0 gf.fst gf.snd
        fun j => by simp [Φ_fe]
  simp_rw [hinner]
  let Ψ_a : (Fin m → Fin n → ZMod q) → Fin m → Fin n → ZMod q :=
    fun a' i => ∑ j, (U i j : ZMod q) • a' j
  let Ψ_x : (Fin (m - 1) → ℝ) × (Fin m → ℝ) → EuclideanSpace ℝ (Fin m) :=
    fun p => WithLp.toLp 2 ((dropFirstCol U).map (Int.cast : ℤ → ℝ) *ᵥ p.fst + p.snd)
  have hmap_x : Measure.map Ψ_x (μ_g.prod ν_f) = ν_cont :=
    gaussianVec_ellipsoid_add_eq_gaussianWeight ((dropFirstCol U).map (Int.cast : ℤ → ℝ))
      hξ hα hU.right.right
  have hprod : (μ_a.prod (μ_g.prod ν_f)).map (Prod.map Ψ_a Ψ_x) = μ_a.prod ν_cont := by
    rw [← Measure.map_prod_map _ _ (measurable_of_countable _) (by fun_prop),
      map_zmodMat_uniform (n := n) q U hU.left, hmap_x]
  symm
  exact Eq.trans (bind_prod_discreteGaussian_map_eq (gridLattice m q) s_p hs_p μ_a ν_cont F)
    (hprod ▸ Measure.bind_map
      ((measurable_of_countable Ψ_a).prodMap (by fun_prop : Measurable Ψ_x)).aemeasurable
      (measurable_discreteGaussian_map_const (gridLattice m q) s_p hs_p F).aemeasurable)

/-- Total-variation bound between the pushed-forward real `FirstErrorless` distribution under
`extLWERedKernel` and `extLWERealSample` ([BrakerskiLangloisPeikertRegevStehle2013],
Lemma 4.7 proof, pp. 15-16). -/
lemma tvDist_extLWERedKernel_real_le {n m q : ℕ} [NeZero q] [NeZero m]
    (s : Fin n → ZMod q) {z : Fin m → ℤ} {ξ α s_p ε : ℝ} (hξ : 0 < ξ) (hα : 0 < α)
    (hs_p : 0 < s_p) (hε : 0 < ε)
    (hη : ZLattice.smoothingParameter (gridLattice m q) ε ≤ s_p)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU : IsQualityBasis z ξ U) :
    let t := √((ξ * α) ^ 2 + s_p ^ 2)
    have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
    tvDist ((extLWERedKernel q z ξ α U hs_p) ∘ₘ
        (firstErrorlessRealVec m q s (torusGaussian α)))
      (extLWERealSample m q s ht z) ≤ 4 * ε := by
  intro t ht
  have hr : 0 < ξ * α := mul_pos hξ hα
  have _ : IsZLattice ℝ (gridLattice m q) := isZLattice_gridLattice (NeZero.pos q)
  have _ := isProbabilityMeasure_gaussianAddDiscreteMeasure (gridLattice m q) (ξ * α) s_p hr hs_p
  rw [extLWERedKernel_comp_firstErrorlessRealVec s hξ hα hs_p U hU]
  unfold extLWERealSample
  refine (Cslib.ForMathlib.MeasureTheory.tvDist_map_le _ _ (measurable_of_countable _)).trans ?_
  refine (tvDist_prod_le _ _ _ _).trans ?_
  rw [tvDist_self, zero_add]
  exact tvDist_gaussianAddDiscreteMeasure_le (gridLattice m q) (ξ * α) s_p ε hr hs_p hε hη

end

end Cslib.Crypto.LWE.ExtendedLWE
