/-
Copyright (c) 2026 Samuel Schlesinger, Mayank Rathee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Mayank Rathee
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Probability.Gaussian.RegevSample
import CslibFrontier.Foundations.Probability.Gaussian.SuccessiveMinimum
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Discrete Gaussian boundary, non-vacuity, and separation witnesses

Consolidated regression witnesses for discrete Gaussians, smoothing parameters, and successive
minima:
* Non-degeneracy on `ℤ ⊂ ℝ` (`discreteGaussian ≠ PMF.pure 0`) and degenerate zero-lattice
  boundary (`⊥` gives `PMF.pure 0`).
* Two-sided non-vacuity bracket `1/2 < η_{1/2}(2ℤ) ≤ 2`, scaling `η_ε(c • L) = |c| η_ε(L)`,
  and sharp dimension-0 boundary (`η_0 = 0`, `¬ s ≤ η_ε`).
* Strict separation of successive minima `λ₁ = 1 < λ₂ = 3` and non-degenerate MR07 Lemma 3.3
  witness on `ℤ × 3ℤ ⊂ ℝ²`.
-/

-- This regression module intentionally exports no declarations.
set_option linter.privateModule false

open Module ProbabilityTheory MeasureTheory ZLattice
open scoped Pointwise RealInnerProductSpace

noncomputable section

namespace CslibFrontierTests.DiscreteGaussian

/-! ### 1. Non-degeneracy on `ℤ` and degenerate `⊥` boundary -/

private abbrev integerLattice : Submodule ℤ ℝ :=
  Submodule.span ℤ (Set.range (Basis.singleton Unit ℝ))

private def integerOne : integerLattice :=
  ⟨1, Submodule.subset_span ⟨(), Basis.singleton_apply _ _ _⟩⟩

-- A nontrivial lattice Gaussian is not the point mass at zero.
example : discreteGaussian integerLattice 1 (by norm_num) 0 ≠ PMF.pure 0 := by
  intro h
  have hmem : integerOne ∈ (discreteGaussian integerLattice 1 (by norm_num) 0).support := by
    simp
  rw [h, PMF.mem_support_pure_iff] at hmem
  have := congrArg Subtype.val hmem
  norm_num [integerOne] at this

-- Zero lattice boundary: full rank is not required, and the distribution is `PMF.pure 0`.
example : discreteGaussian (⊥ : Submodule ℤ ℝ) 2 (by norm_num) 3 = PMF.pure 0 := by
  ext z
  have hz : z = 0 := Subsingleton.elim _ _
  subst z
  rw [PMF.pure_apply_self, PMF.apply_eq_one_iff, support_discreteGaussian]
  exact Set.eq_singleton_iff_unique_mem.mpr ⟨Set.mem_univ _, fun _ _ ↦ Subsingleton.elim _ _⟩

/-! ### 2. Two-sided smoothing-parameter bracket `1/2 < η_{1/2}(2ℤ) ≤ 2` and dim-0 boundary -/

private def twoBasis : Basis Unit ℝ ℝ :=
  (Basis.singleton Unit ℝ).isUnitSMul (fun _ ↦ (show (2 : ℝ) ≠ 0 by norm_num).isUnit)

private abbrev L := Submodule.span ℤ (Set.range twoBasis)
private abbrev D := LinearMap.BilinForm.dualSubmodule (innerₗ ℝ) L

private instance : DiscreteTopology D := ZLattice.discreteTopology_dualSubmodule L
private instance : IsZLattice ℝ D := ZLattice.isZLattice_dualSubmodule L

private theorem half_mem_D : (1 / 2 : ℝ) ∈ D := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    apply Submodule.mem_one.mpr
    exact ⟨1, by norm_num [twoBasis, Basis.isUnitSMul_apply]⟩
  | zero => simp
  | add x y _ _ hx' hy' => simpa only [map_add] using add_mem hx' hy'
  | smul n x _ hx' => simpa only [LinearMap.map_smul_of_tower] using Submodule.smul_mem _ n hx'

private theorem neg_half_mem_D : (-1 / 2 : ℝ) ∈ D := by
  simpa only [neg_div] using D.neg_mem half_mem_D

private theorem dual_gap (w : D) (hw : w ≠ 0) : (1 / 2 : ℝ) ≤ ‖(w : ℝ)‖ := by
  have hm := w.property (twoBasis ()) (Submodule.subset_span (Set.mem_range_self ()))
  obtain ⟨k, hk⟩ := Submodule.mem_one.mp hm
  have hk' : (k : ℝ) = (w : ℝ) * 2 := by
    simpa [twoBasis, Basis.isUnitSMul_apply, real_inner_comm, mul_comm] using hk
  have hkn : k ≠ 0 := by
    intro h
    apply hw
    apply Subtype.ext
    change (w : ℝ) = 0
    rw [h, Int.cast_zero] at hk'
    linarith
  have ha : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast (Int.one_le_abs hkn)
  rw [hk', abs_mul] at ha
  norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ha
  rw [Real.norm_eq_abs]
  linarith

private theorem minimum_D : ZLattice.minimum D = 1 / 2 := by
  apply le_antisymm
  · have hle := ZLattice.minimum_le_norm half_mem_D (by norm_num)
    simpa only [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using hle
  · have hDne : D ≠ ⊥ := by
      intro hbot
      have hmem : (1 / 2 : ℝ) ∈ (⊥ : Submodule ℤ ℝ) := hbot ▸ half_mem_D
      have h0 : (1 / 2 : ℝ) = 0 := (Submodule.mem_bot ℤ).mp hmem
      norm_num at h0
    rw [ZLattice.le_minimum_iff hDne]
    intro v hv hv0
    exact dual_gap ⟨v, hv⟩ (fun h ↦ hv0 (congrArg Subtype.val h))

private theorem dualMass_half_gt :
    (3 / 2 : ℝ) < ZLattice.gaussianMass D (1 / (1 / 2 : ℝ)) 0 - 1 := by
  classical
  rw [ZLattice.gaussianMass_zero_sub_one_eq_tsum D (1 / (1 / 2 : ℝ)) (by norm_num)]
  have hsum : Summable (fun w : ↥{w : D | w ≠ 0} ↦ gaussianWeight (1 / (1 / 2 : ℝ)) (w : ℝ)) := by
    simpa only [Function.comp_def, sub_zero] using
      (ZLattice.summable_gaussianWeight D (1 / (1 / 2 : ℝ)) (by norm_num) 0).comp_injective
        (Subtype.val_injective (p := (· ∈ ({w : D | w ≠ 0} : Set D))))
  let w₁ : ↥{w : D | w ≠ 0} :=
    ⟨⟨(1 / 2 : ℝ), half_mem_D⟩, fun h ↦ by
      have h0 : (1 / 2 : ℝ) = 0 := congrArg Subtype.val h
      norm_num at h0⟩
  let w₂ : ↥{w : D | w ≠ 0} :=
    ⟨⟨(-1 / 2 : ℝ), neg_half_mem_D⟩, fun h ↦ by
      have h0 : (-1 / 2 : ℝ) = 0 := congrArg Subtype.val h
      norm_num at h0⟩
  have hne : w₁ ≠ w₂ := by
    intro h
    have h0 : (1 / 2 : ℝ) = -1 / 2 := congrArg (fun u : ↥{w : D | w ≠ 0} ↦ (u.val : ℝ)) h
    norm_num at h0
  have hfin := hsum.sum_le_tsum ({w₁, w₂} : Finset ↥{w : D | w ≠ 0})
    fun w _ ↦ (gaussianWeight_pos _ _).le
  rw [Finset.sum_pair hne] at hfin
  have hw₁ : (3 / 4 : ℝ) < gaussianWeight (1 / (1 / 2 : ℝ)) (w₁.val : ℝ) := by
    have hnorm : ‖(w₁.val : ℝ)‖ = 1 / 2 := by
      change ‖(1 / 2 : ℝ)‖ = 1 / 2
      norm_num
    have hexp : -Real.pi * ‖(w₁.val : ℝ)‖ ^ 2 / (1 / (1 / 2 : ℝ)) ^ 2 = -Real.pi / 16 := by
      rw [hnorm]
      ring
    rw [gaussianWeight, hexp]
    have h1 := Real.add_one_le_exp (-Real.pi / 16)
    linarith [Real.pi_lt_four]
  have hw₂ : (3 / 4 : ℝ) < gaussianWeight (1 / (1 / 2 : ℝ)) (w₂.val : ℝ) := by
    have hnorm : ‖(w₂.val : ℝ)‖ = 1 / 2 := by
      change ‖(-1 / 2 : ℝ)‖ = 1 / 2
      norm_num
    have hexp : -Real.pi * ‖(w₂.val : ℝ)‖ ^ 2 / (1 / (1 / 2 : ℝ)) ^ 2 = -Real.pi / 16 := by
      rw [hnorm]
      ring
    rw [gaussianWeight, hexp]
    have h1 := Real.add_one_le_exp (-Real.pi / 16)
    linarith [Real.pi_lt_four]
  linarith

/-- Two-sided non-vacuity bracket `1/2 < η_{1/2}(2ℤ) ≤ 2`. -/
example :
    (1 / 2 : ℝ) < ZLattice.smoothingParameter L (1 / 2) ∧
      ZLattice.smoothingParameter L (1 / 2) ≤ 2 := by
  refine ⟨?_, ?_⟩
  · by_contra hle
    have hmass := (ZLattice.smoothingParameter_le_iff L (by norm_num) (by norm_num)).mp
      (le_of_not_gt hle)
    linarith [dualMass_half_gt]
  · have h := ZLattice.smoothingParameter_le_sqrt_div_minimum_dual L
    rw [finrank_self, pow_one, Nat.cast_one, Real.sqrt_one, minimum_D] at h
    norm_num at h
    exact h

/-- Scaling `η_ε(c • L) = |c| * η_ε(L)` for `c ≠ 0` and `ε > 0` (positive and negative scalars). -/
example :
    ZLattice.smoothingParameter ((-2 : ℝ) • L) (1 / 2) =
      2 * ZLattice.smoothingParameter L (1 / 2) ∧
      ZLattice.smoothingParameter ((3 : ℝ) • L) (1 / 2) =
        3 * ZLattice.smoothingParameter L (1 / 2) := by
  refine ⟨?_, ?_⟩
  · rw [ZLattice.smoothingParameter_smul L (by norm_num) (by norm_num)]
    norm_num
  · rw [ZLattice.smoothingParameter_smul L (by norm_num) (by norm_num), abs_of_pos (by norm_num)]

private abbrev Point := EuclideanSpace ℝ (Fin 0)
private abbrev pointBasis := (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis
private abbrev pointLattice := Submodule.span ℤ (Set.range pointBasis)

/-- Dimension-zero boundary: `η_0 = 0` (sharp `0 ≤ ε` boundary where the admissible set is
`(0, ∞)`), scaling for `ε > 0`, and no positive `s` satisfies `s ≤ η_ε`. -/
example (s : ℝ) (hs : 0 < s) (ε : ℝ) (hε : 0 < ε) :
    ZLattice.smoothingParameter pointLattice 0 = 0 ∧
      ZLattice.smoothingParameter ((2 : ℝ) • pointLattice) ε = 0 ∧
      ¬ s ≤ ZLattice.smoothingParameter pointLattice ε := by
  refine ⟨ZLattice.smoothingParameter_eq_zero_of_subsingleton pointLattice le_rfl, ?_, ?_⟩
  · rw [ZLattice.smoothingParameter_smul pointLattice (by norm_num) hε,
      ZLattice.smoothingParameter_eq_zero_of_subsingleton pointLattice hε.le, mul_zero]
  · rw [ZLattice.le_smoothingParameter_iff pointLattice hs hε]
    have hsub : ZLattice.gaussianMass
        (LinearMap.BilinForm.dualSubmodule (innerₗ Point) pointLattice) (1 / s) 0 - 1 = 0 := by
      let D0 := LinearMap.BilinForm.dualSubmodule (innerₗ Point) pointLattice
      change ZLattice.gaussianMass D0 (1 / s) 0 - 1 = 0
      rw [ZLattice.gaussianMass, tsum_eq_single (0 : D0)
        (fun w hw ↦ absurd (Subsingleton.elim w 0) hw)]
      simp [gaussianWeight]
    linarith

/-! ### 3. Strict separation of successive minima on `ℤ × 3ℤ ⊂ ℝ²` (`λ₁ = 1 < λ₂ = 3`) -/

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def rectBasis : Basis (Fin 2) ℝ Plane :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.isUnitSMul
    (fun i ↦ isUnit_iff_ne_zero.mpr (by fin_cases i <;> norm_num : (![1, 3] : Fin 2 → ℝ) i ≠ 0))

private abbrev L2 := Submodule.span ℤ (Set.range rectBasis)

private theorem norm_rectBasis_zero : ‖rectBasis 0‖ = 1 := by
  simp [rectBasis, Basis.isUnitSMul_apply]

private theorem norm_rectBasis_one : ‖rectBasis 1‖ = 3 := by
  simp [rectBasis, Basis.isUnitSMul_apply, EuclideanSpace.norm_eq]

private theorem L2_ne_bot : L2 ≠ ⊥ := by
  refine (Submodule.ne_bot_iff _).2 ⟨rectBasis 0, Submodule.subset_span (Set.mem_range_self 0), ?_⟩
  intro h
  have := norm_rectBasis_zero
  rw [h, norm_zero] at this
  norm_num at this

private theorem L2_mem_coords {v : Plane} (hv : v ∈ L2) :
    ∃ a b : ℤ, v 0 = a ∧ v 1 = 3 * b := by
  have hrepr := (rectBasis.mem_span_iff_repr_mem ℤ v).1 hv
  obtain ⟨a, ha⟩ := hrepr 0
  obtain ⟨b, hb⟩ := hrepr 1
  refine ⟨a, b, ?_, ?_⟩
  · have h0 : rectBasis.repr v 0 = v 0 := by
      simp [rectBasis, Basis.repr_isUnitSMul]
    rw [h0] at ha
    simpa only [algebraMap_int_eq, eq_intCast] using ha.symm
  · have h1 : rectBasis.repr v 1 = v 1 / 3 := by
      simp [rectBasis, Basis.repr_isUnitSMul, Units.smul_def, div_eq_inv_mul]
    rw [h1] at hb
    have h1' : (b : ℝ) = v 1 / 3 := by simpa only [algebraMap_int_eq, eq_intCast] using hb
    linarith

private theorem L2_minimum : ZLattice.minimum L2 = 1 := by
  apply le_antisymm
  · have hv0 : rectBasis 0 ≠ 0 := by
      intro h; have := norm_rectBasis_zero; rw [h, norm_zero] at this; norm_num at this
    exact norm_rectBasis_zero ▸ ZLattice.minimum_le_norm (Submodule.subset_span ⟨0, rfl⟩) hv0
  · rw [ZLattice.le_minimum_iff L2_ne_bot]
    intro v hv hv0
    obtain ⟨a, b, ha, hb⟩ := L2_mem_coords hv
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h
      push Not at h
      apply hv0
      ext i
      fin_cases i
      · simp [ha, h.1]
      · simp [hb, h.2]
    have hsq : (1 : ℝ) ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      rcases hab with ha0 | hb0
      · have h1 : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs ha0
        rw [Real.norm_eq_abs, Real.norm_eq_abs, ha]
        nlinarith [sq_nonneg |v 1|]
      · have h1 : (1 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast Int.one_le_abs hb0
        rw [Real.norm_eq_abs, Real.norm_eq_abs, hb, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        nlinarith [sq_nonneg |v 0|]
    nlinarith [norm_nonneg v]

private theorem L2_successiveMinimum_two : ZLattice.successiveMinimum L2 2 = 3 := by
  apply le_antisymm
  · refine ZLattice.successiveMinimum_le_of_linearIndependent rectBasis.linearIndependent
      (fun i ↦ Submodule.subset_span (Set.mem_range_self i)) (by norm_num) fun i ↦ ?_
    fin_cases i
    · simpa only [Fin.zero_eta, norm_rectBasis_zero] using (by norm_num : (1 : ℝ) ≤ 3)
    · simpa only [Fin.mk_one, norm_rectBasis_one] using le_rfl
  · by_contra hlt
    push Not at hlt
    obtain ⟨v, hli, hmem, hle⟩ :=
      ZLattice.exists_linearIndependent_norm_le_successiveMinimum L2 (k := 2)
        (by rw [finrank_euclideanSpace_fin])
    have hsub : Set.range v ⊆ (Submodule.span ℝ ({rectBasis 0} : Set Plane) : Set Plane) := by
      rintro _ ⟨i, rfl⟩
      obtain ⟨a, b, ha, hb⟩ := L2_mem_coords (hmem i)
      have hb0 : b = 0 := by
        by_contra hbn
        have h1 : (1 : ℝ) ≤ |(b : ℝ)| := by exact_mod_cast Int.one_le_abs hbn
        have hcoord : |v i 1| ≤ ‖v i‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (v i) 1
        rw [hb, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at hcoord
        linarith [hle i]
      have hv_eq : v i = (a : ℝ) • rectBasis 0 := by
        ext j
        fin_cases j
        · simp [ha, rectBasis, Basis.isUnitSMul_apply]
        · simp [hb, hb0, rectBasis, Basis.isUnitSMul_apply]
      rw [hv_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hle1 : 2 ≤ 1 := by
      have hne0 : rectBasis 0 ≠ 0 := by
        intro h; have := norm_rectBasis_zero; rw [h, norm_zero] at this; norm_num at this
      calc
        2 = finrank ℝ (Submodule.span ℝ (Set.range v)) := by
          rw [finrank_span_eq_card hli, Fintype.card_fin]
        _ ≤ finrank ℝ (Submodule.span ℝ ({rectBasis 0} : Set Plane)) :=
          Submodule.finrank_mono (Submodule.span_le.2 hsub)
        _ = 1 := finrank_span_singleton hne0
    omega

/-- On `ℤ × 3ℤ`, `λ₁ = 1 < λ₂ = 3` strictly separates the two successive minima. -/
example : ZLattice.minimum L2 < ZLattice.successiveMinimum L2 2 := by
  rw [L2_minimum, L2_successiveMinimum_two]
  norm_num

/-- Non-degenerate MR07 Lemma 3.3 witness on `ℤ × 3ℤ` (`n = 2`, `λ₂ = 3`, `ε = 1/2`):
strictly positive smoothing parameter and logarithmic RHS, plus dual-mass core bound. -/
example :
    0 < ZLattice.smoothingParameter L2 (1 / 2) ∧
      ZLattice.smoothingParameter L2 (1 / 2) ≤
        Real.sqrt (Real.log (2 * (finrank ℝ Plane : ℝ) * (1 + 1 / (1 / 2 : ℝ))) / Real.pi) *
          ZLattice.successiveMinimum L2 (finrank ℝ Plane) ∧
      0 < Real.sqrt (Real.log (2 * (finrank ℝ Plane : ℝ) * (1 + 1 / (1 / 2 : ℝ))) / Real.pi) *
          ZLattice.successiveMinimum L2 (finrank ℝ Plane) ∧
      ZLattice.gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ Plane) L2)
          (1 / (Real.sqrt (Real.log (2 * (finrank ℝ Plane : ℝ) * (1 + 1 / (1 / 2 : ℝ))) /
            Real.pi) * ZLattice.successiveMinimum L2 (finrank ℝ Plane))) 0 - 1 ≤ 1 / 2 := by
  have hrhs :
      0 < Real.sqrt (Real.log (2 * (finrank ℝ Plane : ℝ) * (1 + 1 / (1 / 2 : ℝ))) / Real.pi) *
          ZLattice.successiveMinimum L2 (finrank ℝ Plane) := by
    rw [finrank_euclideanSpace_fin, L2_successiveMinimum_two]
    have harg : (1 : ℝ) < 2 * (2 : ℕ) * (1 + 1 / (1 / 2 : ℝ)) := by norm_num
    exact mul_pos (Real.sqrt_pos.mpr (div_pos (Real.log_pos harg) Real.pi_pos)) (by norm_num)
  exact ⟨ZLattice.smoothingParameter_pos L2 (by norm_num),
    ZLattice.smoothingParameter_le_sqrt_log_mul_successiveMinimum L2 (1 / 2) (by norm_num), hrhs,
    ZLattice.gaussianMass_dual_sub_one_le_of_successiveMinimum L2 (1 / 2) (by norm_num) _ hrhs
      le_rfl⟩

/-- Explicit 1-D `ℤ` smoothing bracket at the boundary `ε = 1` (`1/2 ≤ η₁(ℤ) ≤ √2`) and
mod-`2` residue uniformity of `discreteGaussianInt` at `s = 4 ≥ 2 √3 ≥ 2 η_{1/2}(ℤ)`. -/
example :
    (1 / 2 : ℝ) ≤ ZLattice.smoothingParameter ZLattice.intLatticeReal 1 ∧
      ZLattice.smoothingParameter ZLattice.intLatticeReal 1 ≤ Real.sqrt 2 ∧
      Cslib.Probability.CloseTo
        ((ZLattice.discreteGaussianInt 4 (by norm_num) 0).map (Int.cast : ℤ → ZMod 2))
        (Cslib.Probability.PMF.uniformOfFintype (ZMod 2))
        (ENNReal.ofReal ((1 / 2 : ℝ) / (2 * (1 - (1 / 2 : ℝ))))) := by
  have h1 := Cslib.ForMathlib.ZLattice.smoothingParameter_intLatticeReal_halfPow_le 0
  have hhalf := Cslib.ForMathlib.ZLattice.smoothingParameter_intLatticeReal_halfPow_le 1
  norm_num at h1 hhalf
  have hwidth : (2 : ℝ) * ZLattice.smoothingParameter ZLattice.intLatticeReal (1 / 2) ≤ 4 := by
    have hsq : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  exact ⟨Cslib.ForMathlib.ZLattice.half_le_smoothingParameter_intLatticeReal (by norm_num) le_rfl,
    h1,
    Cslib.ForMathlib.ZLattice.closeTo_map_intCast_discreteGaussianInt_uniform 2 4 (by norm_num) 0
      (1 / 2) (by norm_num) (by norm_num) (by simpa using hwidth)⟩

end CslibFrontierTests.DiscreteGaussian
