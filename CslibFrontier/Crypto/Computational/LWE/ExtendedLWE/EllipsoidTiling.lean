/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.Quality
public import CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.ReductionHelpers

import CslibFrontier.Foundations.MeasureTheory.Integral.PeriodicTiling
import CslibFrontier.Foundations.Probability.Gaussian.PeikertSample
import CslibFrontier.Foundations.Probability.Gaussian.ShiftBounds

/-!
# Ellipsoidal Gaussian Riemann-Sum Bound (Internal)

Riemann-sum upper bound for ellipsoidal Gaussians along unimodular slices, used in the uniform
`extLWE` reduction (`UnifReduction.lean`).

## Main results

* `Cslib.Crypto.LWE.ExtendedLWE.ellipsoid_discrete_le_tiling`: combines subspace Riemann-sum
  domination and `(0, 1]^{m - 1}` torus tiling along a slice `y0`.

## References

* [Z. Brakerski, A. Langlois, C. Peikert, O. Regev, and D. Stehlé, *Classical Hardness of
  Learning with Errors*][BrakerskiLangloisPeikertRegevStehle2013], Section 4.2 (Lemma 4.7 proof,
  pp. 15–16 of arXiv:1306.0281v1).
-/

open scoped Matrix BigOperators
open ProbabilityTheory MeasureTheory
open Cslib.Crypto.LWE.ModulusSwitch
open Cslib.Crypto.SIS.MR07
open Cslib.ForMathlib.ProbabilityTheory

namespace Cslib.Crypto.LWE.ExtendedLWE

public section
/-! ## Ellipsoidal Riemann-Sum Bound -/

private lemma fracVecLin_mulVec_finProdTailSplit {m q : ℕ} [NeZero m]
    (U : Matrix (Fin m) (Fin m) ℤ) (y0 : ℤ) (y' : Fin (m - 1) → ℤ) :
    fracVecLin q (U *ᵥ finProdTailSplit m (y0, y')) =
      WithLp.toLp 2 ((y0 / (q : ℝ)) • (fun i => (U i ⟨0, NeZero.pos m⟩ : ℝ)) +
        ((dropFirstCol U).map (Int.cast : ℤ → ℝ)) *ᵥ fun j => (y' j : ℝ) / q) := by
  ext i
  change (q : ℝ)⁻¹ * ((∑ j : Fin m, U i j * finProdTailSplit m (y0, y') j : ℤ) : ℝ) = _
  rw [sum_mul_finProdTailSplit m (fun j => U i j) y0 y']
  push_cast
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ← div_eq_inv_mul, add_div, Finset.sum_div]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun k _ => by
      simp [dropFirstCol]; ring

private lemma measurable_ofReal_gaussianWeight_mulVec {m d : ℕ} (s : ℝ)
    (U' : Matrix (Fin m) (Fin d) ℝ) {ι : Type*} [MeasurableSpace ι]
    {g : ι → Fin d → ℝ} (hg : Measurable g) :
    Measurable fun x => ENNReal.ofReal (gaussianWeight s (WithLp.toLp 2 (U' *ᵥ g x))) :=
  ENNReal.measurable_ofReal.comp ((continuous_gaussianWeight s).measurable.comp
    ((PiLp.continuous_toLp 2 _).measurable.comp
      ((LinearMap.continuous_on_pi U'.mulVecLin).measurable.comp hg)))

/-- Subspace Riemann-sum domination for shifted `q⁻¹ ℤ^{m - 1}` points. -/
private lemma ellipsoid_sub_riemann_sum_le {m q : ℕ} [NeZero q]
    {ξ α s_p ε : ℝ} (hξ : 0 < ξ) (hα : 0 < α) (hs_p : 0 < s_p)
    (hε : 0 < ε) (hη_α : ZLattice.smoothingParameter (gridLattice (m - 1) q) ε ≤ α)
    {U : Matrix (Fin m) (Fin m) ℤ} (hU_det : U.det ≠ 0)
    (hsv : ∀ k : Fin (Fintype.card (Fin (m - 1))),
      Cslib.ForMathlib.Matrix.singularValues ((dropFirstCol U).map (Int.cast : ℤ → ℝ)) k ≤ ξ)
    (c' : Fin (m - 1) → ℝ) :
    let t := √((ξ * α) ^ 2 + s_p ^ 2)
    let U' := (dropFirstCol U).map (Int.cast : ℤ → ℝ)
    ∑' y' : Fin (m - 1) → ℤ,
      ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 (U' *ᵥ fun j => (y' j : ℝ) / q + c' j))) ≤
      ENNReal.ofReal ((1 + ε) * (q : ℝ) ^ (m - 1)) *
        ∫⁻ w' : Fin (m - 1) → ℝ, ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 (U' *ᵥ w')))
          ∂volume := by
  intro t U'
  have _ : IsZLattice ℝ (gridLattice (m - 1) q) := isZLattice_gridLattice (NeZero.pos q)
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have hpos := Cslib.ForMathlib.Matrix.eigenvalues_conjTranspose_mul_self_pos
    U' (dropFirstCol_mulVec_inj hU_det)
  let I₀ : ℝ := ∏ k : Fin (m - 1),
    t / √((Matrix.isHermitian_conjTranspose_mul_self U').eigenvalues k)
  have hI0_pos : 0 < I₀ := Finset.prod_pos fun k _ => div_pos ht (Real.sqrt_pos.mpr (hpos k))
  obtain ⟨μ_Q, hμ_Q, hconv⟩ := gaussianWeight_mulVec_conv U' hpos hξ hα
    (show ξ * α < t from Real.lt_sqrt_of_sq_lt (by nlinarith [sq_pos_of_pos hs_p])) hsv
  rw [gaussianWeight_mulVec_integral U' hpos ht]
  refine (ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hI0_pos).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mp ?_
  have hm_term (y' : Fin (m - 1) → ℤ) : AEMeasurable (fun δ : Fin (m - 1) → ℝ =>
      ENNReal.ofReal (gaussianWeight α (WithLp.toLp 2 ((fun j => (y' j : ℝ) / q + c' j) - δ)) /
        α ^ (m - 1))) μ_Q :=
    ((ENNReal.measurable_ofReal.comp (((continuous_gaussianWeight α).measurable.comp
      ((PiLp.continuous_toLp 2 _).measurable.comp
        (measurable_const.sub measurable_id))).div_const _))).aemeasurable
  rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right,
    tsum_congr fun y' => by rw [← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hI0_pos, hconv],
    ← lintegral_tsum hm_term]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal ((1 + ε) * (q : ℝ) ^ (m - 1)))
    fun δ => ?_).trans_eq (by simp [hμ_Q.measure_univ])
  let eL : (Fin (m - 1) → ℤ) ≃ ↥(gridLattice (m - 1) q) :=
    ⟨fun y' => ⟨fracVecLin q y', (ModulusSwitch.mem_gridLattice_iff _).mpr ⟨y', rfl⟩⟩,
      fun v => gridCoord q v.val, gridCoord_fracVecLin q,
      fun v => Subtype.ext (fracVecLin_gridCoord_of_mem q v.property)⟩
  simp_rw [show ∀ y' : Fin (m - 1) → ℤ,
        gaussianWeight α (WithLp.toLp 2 ((fun j => (y' j : ℝ) / q + c' j) - δ)) =
          gaussianWeight α ((eL y').val - WithLp.toLp 2 (δ - c')) from fun y' =>
      congrArg (gaussianWeight α) (by ext j; simp [eL, fracVecLin]; ring)]
  rw [Equiv.tsum_eq eL (fun y : ↥(gridLattice (m - 1) q) =>
        ENNReal.ofReal (gaussianWeight α (y.val - WithLp.toLp 2 (δ - c')) / α ^ (m - 1))),
    ← ENNReal.ofReal_tsum_of_nonneg
      (fun _ => div_nonneg (gaussianWeight_pos _ _).le (by positivity))
      ((ZLattice.summable_gaussianWeight (gridLattice (m - 1) q) α hα _).div_const _),
    tsum_div_const, ← ZLattice.gaussianMass]
  have hbd := (ZLattice.gaussianMass_mem_Icc_of_smoothingParameter_le (gridLattice (m - 1) q)
    α hα ε hε hη_α (WithLp.toLp 2 (δ - c'))).2
  rw [covolume_gridLattice_eq (m - 1) q, finrank_euclideanSpace_fin, inv_pow] at hbd
  exact ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right hbd (by positivity)).trans_eq
    (by field_simp [hα.ne']))

/-- Ellipsoidal Riemann-sum upper bound for `gaussianWeight t` along a unimodular slice `m_0`
([BrakerskiLangloisPeikertRegevStehle2013], Lemma 4.7 proof, pp. 15-16). -/
private lemma ellipsoid_riemann_sum_le {m q : ℕ} [NeZero m] [NeZero q]
    {ξ α s_p ε : ℝ} (hξ : 0 < ξ) (hα : 0 < α) (hs_p : 0 < s_p)
    (hε : 0 < ε) (hη_α : ZLattice.smoothingParameter (gridLattice (m - 1) q) ε ≤ α)
    {U : Matrix (Fin m) (Fin m) ℤ} (hU_det : U.det ≠ 0)
    (hsv : ∀ k : Fin (Fintype.card (Fin (m - 1))),
      Cslib.ForMathlib.Matrix.singularValues ((dropFirstCol U).map (Int.cast : ℤ → ℝ)) k ≤ ξ)
    (m_0 : ℤ) :
    let t := √((ξ * α) ^ 2 + s_p ^ 2)
    let col0 : Fin m → ℝ := fun i => (U i ⟨0, NeZero.pos m⟩ : ℝ)
    let U' := (dropFirstCol U).map (Int.cast : ℤ → ℝ)
    ∑' y' : Fin (m - 1) → ℤ,
      ENNReal.ofReal (gaussianWeight t (fracVecLin q (U *ᵥ finProdTailSplit m (m_0, y')))) ≤
      ENNReal.ofReal ((1 + ε) * (q : ℝ) ^ (m - 1)) *
        ∫⁻ w' : Fin (m - 1) → ℝ,
          ENNReal.ofReal (gaussianWeight t
            (WithLp.toLp 2 ((m_0 / (q : ℝ)) • col0 + U' *ᵥ w'))) ∂volume := by
  intro t col0 U'
  let T := Matrix.toEuclideanLin U'
  let v0 : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 ((m_0 / (q : ℝ)) • col0)
  obtain ⟨c_euc, hc_eq⟩ := ((LinearMap.range T).orthogonalProjectionOnto v0).property
  let c' : Fin (m - 1) → ℝ := c_euc.ofLp
  let v_perp : EuclideanSpace ℝ (Fin m) :=
    v0 - ((LinearMap.range T).orthogonalProjectionOnto v0).val
  have hsplit (w' : Fin (m - 1) → ℝ) :
      gaussianWeight t (WithLp.toLp 2 ((m_0 / (q : ℝ)) • col0 + U' *ᵥ w')) =
        gaussianWeight t v_perp * gaussianWeight t (WithLp.toLp 2 (U' *ᵥ (w' + c'))) := by
    have hvec : WithLp.toLp 2 ((m_0 / (q : ℝ)) • col0 + U' *ᵥ w') =
        v_perp + T (WithLp.toLp 2 (w' + c')) := by
      ext i; dsimp only [v_perp]; rw [← hc_eq]; simp [v0, T, c']
    have horth : inner ℝ v_perp (T (WithLp.toLp 2 (w' + c'))) = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp ((LinearMap.range T).sub_starProjection_mem_orthogonal
        v0) _ (LinearMap.mem_range.mpr ⟨_, rfl⟩)
    rw [hvec, gaussianWeight, gaussianWeight, gaussianWeight, norm_add_sq_real, horth, mul_zero,
      add_zero, show ‖T (WithLp.toLp 2 (w' + c'))‖ = ‖WithLp.toLp 2 (U' *ᵥ (w' + c'))‖ from rfl,
      mul_add, add_div, Real.exp_add]
  have hpt (y' : Fin (m - 1) → ℤ) :
      ENNReal.ofReal (gaussianWeight t (fracVecLin q (U *ᵥ finProdTailSplit m (m_0, y')))) =
        ENNReal.ofReal (gaussianWeight t v_perp) * ENNReal.ofReal
          (gaussianWeight t (WithLp.toLp 2 (U' *ᵥ fun j => (y' j : ℝ) / q + c' j))) := by
    rw [fracVecLin_mulVec_finProdTailSplit, hsplit, ENNReal.ofReal_mul (gaussianWeight_pos _ _).le]
    rfl
  simp_rw [hpt, ENNReal.tsum_mul_left, hsplit, ENNReal.ofReal_mul (gaussianWeight_pos _ _).le]
  rw [lintegral_const_mul _
        (measurable_ofReal_gaussianWeight_mulVec t U' (measurable_add_const c')),
    lintegral_add_right_eq_self
      (fun w' => ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 (U' *ᵥ w')))) c',
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (ellipsoid_sub_riemann_sum_le hξ hα hs_p hε hη_α hU_det hsv c') zero_le

/-- Expresses the `(0, 1]^{m - 1}` torus-tiled integral of shifted `gaussianWeight t` points
along `(y0, q * k' + v')` as the continuous Euclidean integral over `Fin (m - 1) → ℝ`. -/
private lemma ellipsoid_tiling_eq {m q : ℕ} [NeZero q] [NeZero m]
    (U : Matrix (Fin m) (Fin m) ℤ) {t : ℝ} (v' : Fin (m - 1) → ZMod q) (y0 : ℤ) :
    let U' := (dropFirstCol U).map (Int.cast : ℤ → ℝ)
    let col0 : Fin m → ℝ := fun i => (U i ⟨0, NeZero.pos m⟩ : ℝ)
    (∫⁻ u' : Fin (m - 1) → ℝ, ∑' k' : Fin (m - 1) → ℤ,
      ENNReal.ofReal (gaussianWeight t (fracVecLin q (U *ᵥ finProdTailSplit m
        (y0, fun j => q * k' j + (v' j).val)) - WithLp.toLp 2 (U' *ᵥ u')))
      ∂(Measure.pi fun _ : Fin (m - 1) => volume.restrict (Set.Ioc (0 : ℝ) 1))) =
      ∫⁻ w' : Fin (m - 1) → ℝ, ENNReal.ofReal (gaussianWeight t
        (WithLp.toLp 2 ((y0 / (q : ℝ)) • col0 + U' *ᵥ w'))) ∂volume := by
  intro U' col0
  let G : (Fin (m - 1) → ℝ) → ENNReal := fun w' =>
    ENNReal.ofReal (gaussianWeight t (WithLp.toLp 2 ((y0 / (q : ℝ)) • col0 + U' *ᵥ w')))
  have hmG : Measurable G := ENNReal.measurable_ofReal.comp
    ((continuous_gaussianWeight t).measurable.comp ((PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_const.add (LinearMap.continuous_on_pi U'.mulVecLin).measurable)))
  have heq (u' : Fin (m - 1) → ℝ) (k' : Fin (m - 1) → ℤ) :
      ENNReal.ofReal (gaussianWeight t (fracVecLin q (U *ᵥ finProdTailSplit m
          (y0, fun j => q * k' j + (v' j).val)) - WithLp.toLp 2 (U' *ᵥ u'))) =
        G (fun j => (k' j : ℝ) + ((v' j).val : ℝ) / q - u' j) := by
    rw [fracVecLin_mulVec_finProdTailSplit]
    congr 2; ext i
    rw [PiLp.sub_apply, PiLp.toLp_apply, PiLp.toLp_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, add_sub_assoc, ← Pi.sub_apply, ← Matrix.mulVec_sub]
    congr 3; ext j; push_cast; field_simp [Nat.cast_ne_zero.mpr (NeZero.ne q)]
  simp_rw [heq]
  exact Cslib.ForMathlib.MeasureTheory.torus_tiling_pi G hmG fun j => ((v' j).val : ℝ) / q

-- game-spelling: exempt[ennreal-in-signature] (internal Gaussian lintegral bound for UnifReduction)
/-- Combines Riemann-sum domination and `(0, 1]^{m - 1}` torus tiling into a direct discrete-sum
vs. tiling-integral bound along a unimodular slice `y0`
([BrakerskiLangloisPeikertRegevStehle2013], Lemma 4.7 proof, pp. 15–16). -/
lemma ellipsoid_discrete_le_tiling {m q : ℕ} [NeZero m] [NeZero q]
    {ξ α s_p ε : ℝ} (hξ : 0 < ξ) (hα : 0 < α) (hs_p : 0 < s_p)
    (hε : 0 < ε) (hη_α : ZLattice.smoothingParameter (gridLattice (m - 1) q) ε ≤ α)
    {U : Matrix (Fin m) (Fin m) ℤ} (hU_det : U.det ≠ 0)
    (hsv : ∀ k : Fin (Fintype.card (Fin (m - 1))),
      Cslib.ForMathlib.Matrix.singularValues ((dropFirstCol U).map (Int.cast : ℤ → ℝ)) k ≤ ξ)
    (v' : Fin (m - 1) → ZMod q) (y0 : ℤ) :
    let t := √((ξ * α) ^ 2 + s_p ^ 2)
    let U' := (dropFirstCol U).map (Int.cast : ℤ → ℝ)
    ∑' y' : Fin (m - 1) → ℤ,
      ENNReal.ofReal (gaussianWeight t (fracVecLin q (U *ᵥ finProdTailSplit m (y0, y')))) ≤
      ENNReal.ofReal ((1 + ε) * (q : ℝ) ^ (m - 1)) *
        ∫⁻ u' : Fin (m - 1) → ℝ, ∑' k' : Fin (m - 1) → ℤ,
          ENNReal.ofReal (gaussianWeight t (fracVecLin q (U *ᵥ finProdTailSplit m
            (y0, fun j => q * k' j + (v' j).val)) - WithLp.toLp 2 (U' *ᵥ u')))
          ∂(Measure.pi fun _ : Fin (m - 1) => volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  intro t U'
  rw [ellipsoid_tiling_eq U v' y0]
  exact ellipsoid_riemann_sum_le hξ hα hs_p hε hη_α hU_det hsv y0

end

end Cslib.Crypto.LWE.ExtendedLWE
