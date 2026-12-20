/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.SmoothingParameter
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import CslibFrontier.Foundations.Analysis.Lattice.QuotientMeasure
import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Integral
import CslibFrontier.Foundations.Probability.Gaussian.Quotient
import CslibFrontier.Foundations.Probability.Gaussian.Standard

/-!
# Almost-periodicity of Gaussian convolutions along lattice spans

Formalizes the first invariance property of Section 4 (Lemma 4.6 core, pp. 18–19) of the fourth
paper of `anthropics/formal-math` (*Public-key encryption from GapSVP, classically*, commit
`6bb031d7`, adapted from `QL.P04.State.Flat`), reusing
`Cslib.ForMathlib.MeasureTheory.abs_integral_sub_le_tvDist_div_two`,
`ZLattice.tvDist_gaussian_shift_quotient_le_of_smoothingParameter_le`,
`ProbabilityTheory.gaussianWeight_withDensity_eq_map_stdGaussian`, and Mathlib's
`ProbabilityTheory.stdGaussian` and `ProbabilityTheory.multivariateGaussian`:

1. **Full-rank periodic flattening**
   (`Cslib.ForMathlib.ZLattice.abs_integral_add_sub_le_of_smoothingParameter_le`): for a full-rank
   discrete lattice `L` with `η_ε(L) ≤ s` (`ε > 0`) and an `L`-periodic `[a, b]`-valued measurable
   function `f`, shifting the width-`s` continuous Gaussian expectation by any `c : E` changes it
   by at most `(b - a) * ε`.
2. **Covariance-splitting monotonicity**
   (`Cslib.ForMathlib.ProbabilityTheory.abs_integral_add_sub_multivariateGaussian_le_of_le`): shift
   invariance for `multivariateGaussian 0 S'` transfers to every dominating covariance `S ≥ S'`.
3. **Sublattice / subspace Gaussian flattening**
   (`Cslib.ForMathlib.ProbabilityTheory.abs_integral_add_sub_multivariateGaussian_le_of_sublattice`)
   for any discrete sublattice `Γ ≤ EuclideanSpace ℝ ι` (not necessarily full-rank) with
   `η_ε(Γ_V) ≤ s` in its real span `V` and covariance `S ≥ (s² / (2π)) • 1`: the
   `multivariateGaussian 0 S` convolution of any `Γ`-periodic `[a, b]`-valued function changes by
   at most `(b - a) * ε` along every `v ∈ V`.

## Main definitions

* `Cslib.ForMathlib.ProbabilityTheory.orthogonalProjectionMatrix`: the matrix in the standard basis
  of the orthogonal projection onto a subspace `V ≤ EuclideanSpace ℝ ι`.

## Main results

* `Cslib.ForMathlib.ZLattice.abs_integral_add_sub_le_of_smoothingParameter_le`: full-rank periodic
  flattening.
* `Cslib.ForMathlib.ProbabilityTheory.abs_integral_add_sub_multivariateGaussian_le_of_le`:
  monotonicity under Loewner covariance dominance.
* `Cslib.ForMathlib.ProbabilityTheory.posSemidef_orthogonalProjectionMatrix`,
  `Cslib.ForMathlib.ProbabilityTheory.orthogonalProjectionMatrix_le_one`,
  `Cslib.ForMathlib.ProbabilityTheory.map_stdGaussian_subtype_eq_multivariateGaussian`: PSD, unit
  bound, and Gaussian pushforward law for the orthogonal projection onto `V`.
* `Cslib.ForMathlib.ProbabilityTheory.abs_integral_add_sub_multivariateGaussian_le_of_sublattice`:
  sublattice flattening along `Submodule.span ℝ (Γ : Set _)`.
-/

public section

noncomputable section

open MeasureTheory Module ProbabilityTheory Real Matrix
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

section ZLatticeFlattening

open ZLattice

namespace Cslib.ForMathlib.ZLattice

/-- Full-rank periodic Gaussian flattening (Paper 4, Fact 2.1 / Lemma 4.6 base step): if `L` is a
full-rank discrete lattice with `η_ε(L) ≤ s` (`ε > 0`) and `f : E → ℝ` is measurable,
`[a, b]`-valued, and `L`-periodic, then shifting the width-`s` continuous Gaussian expectation by
any `c : E` changes it by at most `(b - a) * ε`. -/
theorem abs_integral_add_sub_le_of_smoothingParameter_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {s ε a b : ℝ} (hε : 0 < ε) (hη : smoothingParameter L ε ≤ s)
    {f : E → ℝ} (hf : Measurable f) (hmem : ∀ y, f y ∈ Set.Icc a b)
    (hper : ∀ w ∈ L, ∀ y, f (y + w) = f y) (c : E) :
    let μ := (stdGaussian E).map (fun x => (s / √(2 * π)) • x)
    |∫ g, f (c + g) ∂μ - ∫ g, f g ∂μ| ≤ (b - a) * ε := by
  intro μ
  have hba : 0 ≤ b - a := by linarith [(hmem 0).1, (hmem 0).2]
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · rw [Subsingleton.elim c 0]
    simp only [zero_add, sub_self, abs_zero]
    positivity
  have hs : 0 < s := (smoothingParameter_pos L hε).trans_le hη
  have hμ : μ = volume.withDensity
      (fun x : E => ENNReal.ofReal (gaussianWeight s x / s ^ finrank ℝ E)) :=
    (gaussianWeight_withDensity_eq_map_stdGaussian s hs).symm
  let bL := Module.Free.chooseBasis ℤ L
  let F : Set E := ZSpan.fundamentalDomain (bL.ofZLatticeBasis ℝ)
  have hFop : IsAddFundamentalDomain L.toAddSubgroup.op F volume :=
    Cslib.ForMathlib.MeasureTheory.isAddFundamentalDomain_op_iff.mpr
      (ZLattice.isAddFundamentalDomain bL volume)
  let q : E → E ⧸ L.toAddSubgroup := QuotientAddGroup.mk
  let U : Measure (E ⧸ L.toAddSubgroup) :=
    (ENNReal.ofReal (covolume L))⁻¹ • Measure.map q (volume.restrict F)
  have : IsProbabilityMeasure U := isProbabilityMeasure_normalized_quotient L volume hFop
  have : IsProbabilityMeasure μ := hμ ▸ isProbabilityMeasure_gaussianWeight s hs
  let fbar : E ⧸ L.toAddSubgroup → ℝ := Quotient.lift f fun x y hxy => by
    have h := hper (-x + y) (QuotientAddGroup.leftRel_apply.mp hxy) x
    simpa only [add_neg_cancel_left] using h.symm
  have hfbar_meas : Measurable fbar := QuotientAddGroup.measurable_from_quotient.mpr hf
  have hnear (d : E) : |∫ g, f (d + g) ∂μ - ∫ z, fbar z ∂U| ≤ (b - a) * (ε / 2) := by
    have hshift : μ.map (fun g => d + g) =
        volume.withDensity
          (fun x : E => ENNReal.ofReal (gaussianWeight s (x - d) / s ^ finrank ℝ E)) := by
      rw [hμ, show (fun g : E => d + g) = (· + d) from funext (add_comm d),
        map_add_gaussianWeight_withDensity]
    have hmap : ∫ g, f (d + g) ∂μ = ∫ z, fbar z ∂(μ.map (fun g => d + g)).map q := by
      rw [integral_map QuotientAddGroup.measurable_coe.aemeasurable hfbar_meas.aestronglyMeasurable,
        integral_map (f := fun x => fbar (q x)) (by fun_prop)
          (Measurable.aestronglyMeasurable (by fun_prop))]
      rfl
    have htv := tvDist_gaussian_shift_quotient_le_of_smoothingParameter_le L s hs d hFop ε hε hη
    rw [← hshift] at htv
    rw [hmap]
    exact (Cslib.ForMathlib.MeasureTheory.abs_integral_sub_le_tvDist_div_two
      _ U hfbar_meas (fun z => Quotient.inductionOn z hmem)).trans (by gcongr)
  linarith [abs_sub_le (∫ g, f (c + g) ∂μ) (∫ z, fbar z ∂U) (∫ g, f g ∂μ), hnear c,
    show |∫ g, f g ∂μ - ∫ z, fbar z ∂U| ≤ (b - a) * (ε / 2) by simpa only [zero_add] using hnear 0,
    abs_sub_comm (∫ z, fbar z ∂U) (∫ g, f g ∂μ)]

end Cslib.ForMathlib.ZLattice

end ZLatticeFlattening

open Cslib.ForMathlib.ZLattice (abs_integral_add_sub_le_of_smoothingParameter_le)

namespace Cslib.ForMathlib.ProbabilityTheory

section SublatticeFlattening

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem multivariateGaussian_add_zero {S₁ S₂ : Matrix ι ι ℝ}
    (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) :
    ((multivariateGaussian 0 S₁).prod (multivariateGaussian 0 S₂)).map (fun p => p.1 + p.2) =
      multivariateGaussian 0 (S₁ + S₂) := by
  apply Measure.ext_of_charFun
  ext t
  change charFun ((multivariateGaussian 0 S₁).conv (multivariateGaussian 0 S₂)) t = _
  rw [charFun_conv, charFun_multivariateGaussian h₁, charFun_multivariateGaussian h₂,
    charFun_multivariateGaussian (h₁.add h₂), ← Complex.exp_add]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, Matrix.add_mulVec,
    dotProduct_add, Complex.ofReal_add]
  ring

/-- Covariance-splitting monotonicity (Paper 4, `State/Flat.lean:near_split`): if `0 ≤ S' ≤ S` and
shifting a `multivariateGaussian 0 S'` expectation along `v` changes it by at most `C` from every
base point `a`, then the same bound holds for `multivariateGaussian 0 S`. -/
theorem abs_integral_add_sub_multivariateGaussian_le_of_le {S S' : Matrix ι ι ℝ}
    (hS' : S'.PosSemidef) (hle : S' ≤ S) {M C : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : Measurable f) (hbound : ∀ y, |f y| ≤ M) {v : EuclideanSpace ℝ ι}
    (hshift : ∀ a, |∫ g, f (a + v + g) ∂multivariateGaussian 0 S' -
        ∫ g, f (a + g) ∂multivariateGaussian 0 S'| ≤ C) :
    |∫ g, f (v + g) ∂multivariateGaussian 0 S - ∫ g, f g ∂multivariateGaussian 0 S| ≤ C := by
  have hsub : (S - S').PosSemidef := Matrix.le_iff.mp hle
  have hint (x : EuclideanSpace ℝ ι) :
      Integrable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι => f (p.1 + x + p.2))
        ((multivariateGaussian 0 (S - S')).prod (multivariateGaussian 0 S')) :=
    Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) M
      (.of_forall fun p => by simpa only [Real.norm_eq_abs] using hbound _)
  have hsplit (x : EuclideanSpace ℝ ι) :
      ∫ g, f (x + g) ∂multivariateGaussian 0 S =
        ∫ a, (∫ g, f (a + x + g) ∂multivariateGaussian 0 S') ∂multivariateGaussian 0 (S - S') := by
    have hmap := congrArg (fun ν => ∫ g, f (x + g) ∂ν) (multivariateGaussian_add_zero hsub hS')
    rw [sub_add_cancel] at hmap
    rw [← hmap, integral_map (f := fun g => f (x + g)) (by fun_prop)
      (Measurable.aestronglyMeasurable (by fun_prop)), ← integral_prod _ (hint x)]
    exact integral_congr_ae (.of_forall fun p => by
      dsimp only
      rw [add_left_comm x p.1 p.2, add_assoc p.1 x p.2])
  have h0 : ∫ g, f g ∂multivariateGaussian 0 S =
      ∫ a, (∫ g, f (a + g) ∂multivariateGaussian 0 S') ∂multivariateGaussian 0 (S - S') := by
    simpa only [zero_add, add_zero] using hsplit 0
  rw [hsplit v, h0, ← integral_sub (hint v).integral_prod_left
      (by simpa only [add_zero] using (hint 0).integral_prod_left), ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (.of_forall fun a => by
    simpa only [Real.norm_eq_abs] using hshift a)).trans_eq (by simp)

/-- Matrix in the standard basis of the orthogonal projection onto a subspace
`V ≤ EuclideanSpace ℝ ι`. -/
@[expose] def orthogonalProjectionMatrix (V : Submodule ℝ (EuclideanSpace ℝ ι)) :
    Matrix ι ι ℝ :=
  Matrix.toEuclideanLin.symm V.starProjection.toLinearMap

private theorem orthogonalProjectionMatrix_dotProduct (V : Submodule ℝ (EuclideanSpace ℝ ι))
    (y z : EuclideanSpace ℝ ι) :
    y.ofLp ⬝ᵥ orthogonalProjectionMatrix V *ᵥ z.ofLp =
      ⟪V.orthogonalProjectionOnto y, V.orthogonalProjectionOnto z⟫ := by
  have happ : Matrix.toEuclideanCLM (𝕜 := ℝ) (orthogonalProjectionMatrix V) z =
      (V.orthogonalProjectionOnto z : EuclideanSpace ℝ ι) := by
    change Matrix.toEuclideanLin (orthogonalProjectionMatrix V) z = _
    simp only [orthogonalProjectionMatrix, LinearEquiv.apply_symm_apply,
      ContinuousLinearMap.coe_coe, Submodule.starProjection_apply]
  rw [← Matrix.inner_toEuclideanCLM, happ, real_inner_comm,
    ← V.inner_orthogonalProjectionOnto_eq_of_mem_left (V.orthogonalProjectionOnto z) y,
    real_inner_comm]

private theorem isHermitian_orthogonalProjectionMatrix (V : Submodule ℝ (EuclideanSpace ℝ ι)) :
    (orthogonalProjectionMatrix V).IsHermitian := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff]
  simpa only [orthogonalProjectionMatrix, LinearEquiv.apply_symm_apply] using
    V.starProjection_isSymmetric

/-- The orthogonal projection matrix onto `V` is positive semidefinite. -/
theorem posSemidef_orthogonalProjectionMatrix (V : Submodule ℝ (EuclideanSpace ℝ ι)) :
    (orthogonalProjectionMatrix V).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg (isHermitian_orthogonalProjectionMatrix V) fun y => ?_
  have hy := orthogonalProjectionMatrix_dotProduct V (WithLp.toLp 2 y) (WithLp.toLp 2 y)
  simpa only [star_trivial, WithLp.ofLp_toLp, hy, real_inner_self_eq_norm_sq] using
    sq_nonneg ‖V.orthogonalProjectionOnto (WithLp.toLp 2 y)‖

/-- The orthogonal projection matrix onto `V` satisfies `orthogonalProjectionMatrix V ≤ 1`. -/
theorem orthogonalProjectionMatrix_le_one (V : Submodule ℝ (EuclideanSpace ℝ ι)) :
    orthogonalProjectionMatrix V ≤ 1 := by
  rw [Matrix.le_iff]
  refine .of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_one.sub (isHermitian_orthogonalProjectionMatrix V)) fun y => ?_
  have h1 : y ⬝ᵥ (1 : Matrix ι ι ℝ) *ᵥ y = ‖WithLp.toLp 2 y‖ ^ 2 := by
    rw [Matrix.one_mulVec, EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, sq]
  have hy := orthogonalProjectionMatrix_dotProduct V (WithLp.toLp 2 y) (WithLp.toLp 2 y)
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, h1, sub_nonneg]
  rw [WithLp.ofLp_toLp, real_inner_self_eq_norm_sq] at hy
  rw [hy]
  gcongr
  exact V.norm_orthogonalProjectionOnto_apply_le _

/-- Pushing a scaled `stdGaussian V` into `EuclideanSpace ℝ ι` gives
`multivariateGaussian 0 (c² • orthogonalProjectionMatrix V)`. -/
theorem map_stdGaussian_subtype_eq_multivariateGaussian (V : Submodule ℝ (EuclideanSpace ℝ ι))
    (c : ℝ) :
    ((stdGaussian V).map (fun z : V => c • z)).map V.subtype =
      multivariateGaussian 0 (c ^ 2 • orthogonalProjectionMatrix V) := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_multivariateGaussian ((posSemidef_orthogonalProjectionMatrix V).smul (sq_nonneg c)),
    charFun_apply, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  have hinner (z : V) : ⟪(V.subtype (c • z) : EuclideanSpace ℝ ι), t⟫ =
      ⟪z, c • V.orthogonalProjectionOnto t⟫ := by
    simp only [Submodule.subtype_apply, Submodule.coe_smul_of_tower, real_inner_smul_left]
    rw [← V.inner_orthogonalProjectionOnto_eq_of_mem_left z t, ← real_inner_smul_right]
  simp_rw [hinner]
  rw [← charFun_apply, charFun_stdGaussian, norm_smul, Real.norm_eq_abs]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, orthogonalProjectionMatrix_dotProduct,
    real_inner_self_eq_norm_sq]
  congr 1
  rw [← Complex.ofReal_pow, mul_pow, sq_abs]
  push_cast
  ring

/-- Sublattice / subspace Gaussian flattening (Paper 4, Section 4, Lemma 4.6 core, p. 19): let
`Γ ≤ EuclideanSpace ℝ ι` be any discrete subgroup (not necessarily full-rank), let `V` be its real
span, and let `Γ_V` be `Γ` viewed as a full-rank lattice in `V`. If `η_ε(Γ_V) ≤ s` (`ε > 0`) and
`S ≥ (s² / (2π)) • 1`, then for every measurable `[a, b]`-valued `Γ`-periodic function `f`, every
base point `x`, and every `v ∈ V`, shifting the `multivariateGaussian 0 S` expectation of `f` from
`x` to `x + v` changes it by at most `(b - a) * ε`. -/
theorem abs_integral_add_sub_multivariateGaussian_le_of_sublattice
    (Γ : Submodule ℤ (EuclideanSpace ℝ ι)) [DiscreteTopology Γ]
    {s ε a b : ℝ} (hε : 0 < ε)
    (hη : ZLattice.smoothingParameter
      (ZLattice.comap ℝ Γ (Submodule.span ℝ (Γ : Set (EuclideanSpace ℝ ι))).subtype) ε ≤ s)
    {S : Matrix ι ι ℝ} (hS : (s ^ 2 / (2 * π)) • (1 : Matrix ι ι ℝ) ≤ S)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : Measurable f) (hmem : ∀ y, f y ∈ Set.Icc a b)
    (hper : ∀ w ∈ Γ, ∀ y, f (y + w) = f y)
    (x : EuclideanSpace ℝ ι) {v : EuclideanSpace ℝ ι}
    (hv : v ∈ Submodule.span ℝ (Γ : Set (EuclideanSpace ℝ ι))) :
    |∫ g, f (x + v + g) ∂multivariateGaussian 0 S -
      ∫ g, f (x + g) ∂multivariateGaussian 0 S| ≤ (b - a) * ε := by
  let V : Submodule ℝ (EuclideanSpace ℝ ι) := Submodule.span ℝ (Γ : Set (EuclideanSpace ℝ ι))
  let ΓV : Submodule ℤ V := ZLattice.restrictToSpan Γ
  have : DiscreteTopology ΓV := ZLattice.discreteTopology_restrictToSpan Γ
  have : IsZLattice ℝ ΓV := ZLattice.isZLattice_restrictToSpan Γ
  have hc_nn : 0 ≤ s ^ 2 / (2 * π) := by positivity
  let S' : Matrix ι ι ℝ := (s ^ 2 / (2 * π)) • orthogonalProjectionMatrix V
  have hpush : ((stdGaussian V).map (fun z : V => (s / √(2 * π)) • z)).map V.subtype =
      multivariateGaussian 0 S' := by
    have h := map_stdGaussian_subtype_eq_multivariateGaussian V (s / √(2 * π))
    rwa [div_pow, Real.sq_sqrt (by positivity)] at h
  have hfx := abs_integral_add_sub_multivariateGaussian_le_of_le
    ((posSemidef_orthogonalProjectionMatrix V).smul hc_nn)
    ((smul_le_smul_of_nonneg_left (orthogonalProjectionMatrix_le_one V) hc_nn).trans hS)
    (f := fun y => f (x + y)) (by fun_prop)
    (fun y => abs_le_max_abs_abs (hmem (x + y)).1 (hmem (x + y)).2) (v := v) (C := (b - a) * ε)
    fun u => ?_
  · simpa only [add_assoc] using hfx
  · let g : V → ℝ := fun z => f (x + (u + (z : EuclideanSpace ℝ ι)))
    have hg_per : ∀ w ∈ ΓV, ∀ z : V, g (z + w) = g z := fun w hw z => by
      simpa only [g, Submodule.coe_add, add_assoc] using
        hper (w : EuclideanSpace ℝ ι) hw (x + (u + (z : EuclideanSpace ℝ ι)))
    have hflat := abs_integral_add_sub_le_of_smoothingParameter_le ΓV hε hη
      (f := g) (by fun_prop) (fun z => hmem _) hg_per ⟨v, hv⟩
    rw [← hpush,
      integral_map (f := fun y => f (x + (u + v + y))) (by fun_prop)
        (Measurable.aestronglyMeasurable (by fun_prop)),
      integral_map (f := fun y => f (x + (u + y))) (by fun_prop)
        (Measurable.aestronglyMeasurable (by fun_prop))]
    simpa only [g, Submodule.coe_add, Submodule.subtype_apply, add_assoc, add_left_comm u v] using
      hflat

end SublatticeFlattening

-- Closed concrete non-vacuity witness: periodic flattening on `ℤ ⊂ ℝ` at `s = 1`, `ε = 1 / 2`
-- with `f(x) = (1 + cos(2π x)) / 2` and shift `1 / 2`.
private example :
    let μ := (stdGaussian ℝ).map (fun x => (1 / √(2 * π)) • x)
    let f : ℝ → ℝ := fun x => (1 + Real.cos (2 * π * x)) / 2
    |∫ g, f (1 / 2 + g) ∂μ - ∫ g, f g ∂μ| ≤ 1 / 2 := by
  intro μ f
  let L : Submodule ℤ ℝ := Submodule.span ℤ (Set.range (Basis.singleton Unit ℝ))
  have hspan : L = Submodule.span ℤ ({(1 : ℝ)} : Set ℝ) := by
    simp only [L, Set.range_unique, Basis.singleton_apply]
  have h1mem : (1 : ℝ) ∈ L := hspan ▸ Submodule.subset_span (Set.mem_singleton 1)
  have : DiscreteTopology (LinearMap.BilinForm.dualSubmodule (innerₗ ℝ) L) :=
    ZLattice.discreteTopology_dualSubmodule L
  have : IsZLattice ℝ (LinearMap.BilinForm.dualSubmodule (innerₗ ℝ) L) :=
    ZLattice.isZLattice_dualSubmodule L
  have hmin_ge : 1 ≤ ZLattice.minimum (LinearMap.BilinForm.dualSubmodule (innerₗ ℝ) L) := by
    refine (ZLattice.le_minimum_iff (ZLattice.ne_bot _)).mpr fun w hw hne => ?_
    obtain ⟨k, hk⟩ := hw 1 h1mem
    have hk_eq : w = (k : ℝ) := by
      simpa only [innerₗ_apply_apply, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
        one_mul, LinearMap.toSpanSingleton_apply, zsmul_eq_mul, mul_one] using hk.symm
    have hkne : k ≠ 0 := fun h0 => hne (by rw [hk_eq, h0, Int.cast_zero])
    rw [hk_eq, Real.norm_eq_abs, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hkne
  have hη : ZLattice.smoothingParameter L (1 / 2) ≤ 1 := by
    have hmr := ZLattice.smoothingParameter_le_sqrt_div_minimum_dual L
    simp only [Module.finrank_self, pow_one, Nat.cast_one, Real.sqrt_one] at hmr
    exact hmr.trans (div_le_one_of_le₀ hmin_ge (by linarith))
  have h1 := abs_integral_add_sub_le_of_smoothingParameter_le L one_half_pos hη
    (a := 0) (b := 1) (f := f) (by fun_prop)
    (fun y => ⟨by
      dsimp only [f]
      linarith [Real.neg_one_le_cos (2 * π * y)],
      by
      dsimp only [f]
      linarith [Real.cos_le_one (2 * π * y)]⟩)
    (fun w hw y => by
      rw [hspan] at hw
      obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hw
      simp only [f, ← hk, zsmul_eq_mul, mul_one, mul_add]
      congr 2
      have hper : 2 * π * y + 2 * π * (k : ℝ) = 2 * π * y + (k : ℤ) * (2 * π) := by ring
      rw [hper, Real.cos_add_int_mul_two_pi])
    (1 / 2)
  simpa only [sub_zero, one_mul] using h1

end Cslib.ForMathlib.ProbabilityTheory
