/-
Copyright (c) 2026 Mayank Rathee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Lattice.Minimum
public import CslibFrontier.Foundations.Probability.Gaussian.Discrete
public import CslibFrontier.Foundations.Probability.Gaussian.Int
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice

import CslibFrontier.Foundations.Probability.Gaussian.CenteredTail
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The smoothing parameter of a lattice

The smoothing parameter `η_ε(L)` of a lattice `L` at positive error `ε > 0` is the smallest
positive width `s` such that the nonzero reciprocal-width dual Gaussian mass
`ρ_{1/s}(L* \ {0})` is at most `ε` ([MicciancioRegev2007], Definition 3.1).

For a full-rank discrete lattice in positive dimension, `s ↦ ρ_{1/s}(L* \ {0})` is continuous and
strictly decreasing on `(0, ∞)` with limits `∞` at `0⁺` and `0` at `∞`, so `η_ε(L)` is strictly
positive, attained with exact equality `ρ_{1 / η_ε(L)}(L* \ {0}) = ε`, and strictly decreasing in
`ε`. In dimension zero, `L* \ {0}` is empty and `η_ε(L) = 0` for all `ε ≥ 0`; the order
characterizations `η_ε(L) ≤ s ↔ ρ_{1/s}(L* \ {0}) ≤ ε` and `s ≤ η_ε(L) ↔ ε ≤ ρ_{1/s}(L* \ {0})`
hold uniformly in every dimension (including dimension zero) for all `s > 0` and `ε > 0`.

Smoothing-parameter conversions for the shifted-mass, quotient, convolution, and scalar-projection
bounds live alongside their consuming theorems in `Gaussian.ShiftBounds`, `Gaussian.Quotient`,
`Gaussian.Convolution`, and `Gaussian.Projection`.

## Main definitions

* `ZLattice.smoothingParameter`: the smoothing parameter `η_ε(L)` ([MicciancioRegev2007],
  Definition 3.1).

## Main results

* `ZLattice.smoothingParameter_pos`: strict positivity of `η_ε(L)` for full-rank discrete lattices
  in positive dimension and `ε > 0`.
* `ZLattice.gaussianMass_dual_smoothingParameter`: attainment of the minimum with equality
  `ρ_{1 / η_ε(L)}(L* \ {0}) = ε` in positive dimension.
* `ZLattice.smoothingParameter_le_iff` and `ZLattice.le_smoothingParameter_iff`: exact order
  characterizations of `η_ε(L)` against `ρ_{1/s}(L* \ {0})` in all dimensions (including zero).
* `ZLattice.smoothingParameter_anti` and `ZLattice.smoothingParameter_strictAnti`: monotonicity
  (and strict monotonicity in positive dimension) in `ε`.
* `ZLattice.smoothingParameter_smul`: scaling `η_ε(c • L) = |c| * η_ε(L)` for `c ≠ 0` and `ε > 0`.
* `Cslib.ForMathlib.ZLattice.smoothingParameter_halfPow_le_sqrt_div_minimum_dual`: generalized
  Micciancio–Regev Lemma 3.2, `η_{2^{-s}}(L) ≤ √s / λ₁(L*)` for every `s ≥ finrank ℝ E ≥ 1`.
* `ZLattice.smoothingParameter_le_sqrt_div_minimum_dual`: Micciancio–Regev Lemma 3.2,
  `η_{2^{-n}}(L) ≤ √n / λ₁(L*)` for every full-rank discrete lattice in positive dimension `n ≥ 1`.
* `ZLattice.sqrt_log_div_minimum_dual_le_smoothingParameter`: lower bound
  `√(ln(2 / ε) / π) / λ₁(L*) ≤ η_ε(L)` for every full-rank discrete lattice in positive dimension
  and every `ε > 0`.
* `Cslib.ForMathlib.ZLattice.smoothingParameter_intLatticeReal_halfPow_le`,
  `Cslib.ForMathlib.ZLattice.half_le_smoothingParameter_intLatticeReal`, and
  `Cslib.ForMathlib.ZLattice.gaussianMass_dual_intLatticeReal_sub_one_le_half`: explicit 1-D
  integer lattice upper bound `η_{2^{-k}}(ℤ) ≤ √(k + 2)`, Poisson-summation lower bound
  `1 / 2 ≤ η_ε(ℤ)` for `0 < ε ≤ 1`, and dual-mass bound `ρ_{1/s}(ℤ* \ {0}) ≤ 1 / 2` for `1 ≤ s`.

## References

* [MicciancioRegev2007], Definition 3.1 (p. 10) and Lemma 3.2 (pp. 10–11) of the December 27, 2005
  author's copy (`SIAM J. Comput.` 37(1):267–302, 2007).
-/

public section

noncomputable section

open Filter Module ProbabilityTheory
open scoped Pointwise RealInnerProductSpace Topology

namespace ZLattice

section Basic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (L : Submodule ℤ E)

/-- The smoothing parameter `η_ε(L)` of a lattice `L` at error `ε > 0`
([MicciancioRegev2007], Definition 3.1, p. 10 of the author's copy): the infimum of all
positive widths `s` such that the nonzero reciprocal-width dual Gaussian mass
`ρ_{1/s}(L* \ {0})` is at most `ε`.

For a full-rank discrete lattice in positive dimension and `ε > 0`, this infimum is strictly
positive and attained with equality (`smoothingParameter_pos`,
`gaussianMass_dual_smoothingParameter`). In dimension zero, `L* \ {0}` is empty and
`smoothingParameter L ε = 0` for all `ε ≥ 0` (the infimum of `(0, ∞)`). Outside the domain where
the admissible set is nonempty, `sInf` takes the default real value `0`; the theorems below guard
against empty admissible sets. -/
def smoothingParameter (ε : ℝ) : ℝ :=
  sInf {s : ℝ | 0 < s ∧
    gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (1 / s) 0 - 1 ≤ ε}

/-- The smoothing parameter is always nonnegative. -/
theorem smoothingParameter_nonneg (ε : ℝ) : 0 ≤ smoothingParameter L ε :=
  Real.sInf_nonneg fun _ hs ↦ hs.1.le

/-- Any positive width at which the nonzero dual Gaussian mass is at most `ε` upper-bounds
`η_ε(L)`. -/
theorem smoothingParameter_le_of_dual_mass_le {s ε : ℝ} (hs : 0 < s)
    (hdual : gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (1 / s) 0 - 1 ≤ ε) :
    smoothingParameter L ε ≤ s :=
  csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hs, hdual⟩

private theorem dualMass_eq_zero_of_subsingleton [Subsingleton E] (s : ℝ) :
    gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (1 / s) 0 - 1 = 0 := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  change gaussianMass D (1 / s) 0 - 1 = 0
  rw [gaussianMass, tsum_eq_single (0 : D) (fun w hw ↦ absurd (Subsingleton.elim w 0) hw)]
  simp [gaussianWeight]

/-- In dimension zero, the dual lattice has no nonzero points, so for `ε ≥ 0` the admissible set
is `(0, ∞)` and `η_ε(L) = 0`. -/
theorem smoothingParameter_eq_zero_of_subsingleton [Subsingleton E] {ε : ℝ} (hε : 0 ≤ ε) :
    smoothingParameter L ε = 0 := by
  have hset :
      {s : ℝ | 0 < s ∧
        gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (1 / s) 0 - 1 ≤ ε} =
      Set.Ioi 0 := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi, dualMass_eq_zero_of_subsingleton L s, hε, and_true]
  rw [smoothingParameter, hset, csInf_Ioi]

end Basic

section FullRank

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem gaussianWeight_one_div (s : ℝ) (x : E) :
    gaussianWeight (1 / s) x = Real.exp (-Real.pi * ‖x‖ ^ 2 * s ^ 2) := by
  unfold gaussianWeight
  by_cases hs : s = 0
  · simp [hs]
  · congr 1
    field_simp

private theorem summable_dual_nonzero {s : ℝ} (hs : 0 < s) :
    Summable (fun w : ↥{w : LinearMap.BilinForm.dualSubmodule (innerₗ E) L | w ≠ 0} ↦
      gaussianWeight (1 / s) (w : E)) := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have : DiscreteTopology D := discreteTopology_dualSubmodule L
  simpa only [Function.comp_def, sub_zero] using
    (summable_gaussianWeight D (1 / s) (one_div_pos.mpr hs) 0).comp_injective
      (Subtype.val_injective (p := (· ∈ ({w : D | w ≠ 0} : Set D))))

private theorem exists_dual_ne_zero [Nontrivial E] :
    ∃ w : LinearMap.BilinForm.dualSubmodule (innerₗ E) L, w ≠ 0 := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have : DiscreteTopology D := discreteTopology_dualSubmodule L
  have : IsZLattice ℝ D := isZLattice_dualSubmodule L
  obtain ⟨w, hwD, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ne_bot D)
  exact ⟨⟨w, hwD⟩, fun h ↦ hw0 (congrArg Subtype.val h)⟩

private theorem dualMass_antitone {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (h : s₁ ≤ s₂) :
    gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (1 / s₂) 0 - 1 ≤
      gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (1 / s₁) 0 - 1 := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have : DiscreteTopology D := discreteTopology_dualSubmodule L
  have hs₂ : 0 < s₂ := hs₁.trans_le h
  have hm := gaussianMass_le_of_le D (one_div_pos.mpr hs₂) (one_div_le_one_div_of_le hs₁ h) 0
  linarith

private theorem dualMass_strictAnti [Nontrivial E] {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (h : s₁ < s₂) :
    gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (1 / s₂) 0 - 1 <
      gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (1 / s₁) 0 - 1 := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have : DiscreteTopology D := discreteTopology_dualSubmodule L
  have hs₂ : 0 < s₂ := hs₁.trans h
  rw [gaussianMass_zero_sub_one_eq_tsum D (1 / s₂) (one_div_pos.mpr hs₂),
    gaussianMass_zero_sub_one_eq_tsum D (1 / s₁) (one_div_pos.mpr hs₁)]
  obtain ⟨w₀, hw₀⟩ := exists_dual_ne_zero L
  have hle : ∀ w : ↥{w : D | w ≠ 0},
      gaussianWeight (1 / s₂) (w : E) ≤ gaussianWeight (1 / s₁) (w : E) :=
    fun w ↦ gaussianWeight_le_of_le (one_div_pos.mpr hs₂) (one_div_le_one_div_of_le hs₁ h.le) _
  have hlt : gaussianWeight (1 / s₂) ((⟨w₀, hw₀⟩ : ↥{w : D | w ≠ 0}) : E) <
      gaussianWeight (1 / s₁) ((⟨w₀, hw₀⟩ : ↥{w : D | w ≠ 0}) : E) := by
    rw [gaussianWeight_one_div, gaussianWeight_one_div]
    apply Real.exp_lt_exp.mpr
    have hnorm : 0 < ‖(w₀ : E)‖ := norm_pos_iff.mpr fun h0 ↦ hw₀ (Subtype.ext h0)
    have hsq : s₁ ^ 2 < s₂ ^ 2 := by nlinarith
    have hc : 0 < Real.pi * ‖(w₀ : E)‖ ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos hnorm)
    nlinarith
  exact (summable_dual_nonzero L hs₂).tsum_lt_tsum hle hlt (summable_dual_nonzero L hs₁)

private theorem continuousAt_dualMass {s₀ : ℝ} (hs₀ : 0 < s₀) :
    ContinuousAt
      (fun s : ℝ ↦ gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (1 / s) 0 - 1)
      s₀ := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have : DiscreteTopology D := discreteTopology_dualSubmodule L
  let a := s₀ / 2
  have ha : 0 < a := half_pos hs₀
  have hcont_tsum : ContinuousOn
      (fun s : ℝ ↦ ∑' w : ↥{w : D | w ≠ 0}, gaussianWeight (1 / s) (w : E)) (Set.Ici a) := by
    refine continuousOn_tsum (u := fun w : ↥{w : D | w ≠ 0} ↦ gaussianWeight (1 / a) (w : E))
      (fun w ↦ ?_) (summable_dual_nonzero L ha) (fun w s hs ↦ ?_)
    · have hc : Continuous (fun s : ℝ ↦ gaussianWeight (1 / s) (w : E)) := by
        simp_rw [gaussianWeight_one_div]
        fun_prop
      exact hc.continuousOn
    · rw [Real.norm_of_nonneg (gaussianWeight_pos _ _).le]
      exact gaussianWeight_le_of_le (one_div_pos.mpr (ha.trans_le hs))
        (one_div_le_one_div_of_le ha hs) (w : E)
  have hnhds : Set.Ici a ∈ 𝓝 s₀ := Filter.mem_of_superset (Ioi_mem_nhds (half_lt_self hs₀))
    Set.Ioi_subset_Ici_self
  have hca : ContinuousAt
      (fun s : ℝ ↦ ∑' w : ↥{w : D | w ≠ 0}, gaussianWeight (1 / s) (w : E)) s₀ :=
    hcont_tsum.continuousAt hnhds
  refine hca.congr ?_
  filter_upwards [hnhds] with s hs
  exact (gaussianMass_zero_sub_one_eq_tsum D (1 / s) (one_div_pos.mpr (ha.trans_le hs))).symm

private theorem tendsto_dualMass_atTop :
    Tendsto
      (fun s : ℝ ↦ gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (1 / s) 0 - 1)
      atTop (𝓝 0) := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have : DiscreteTopology D := discreteTopology_dualSubmodule L
  have hsum : Summable (fun w : ↥{w : D | w ≠ 0} ↦ gaussianWeight 1 (w : E)) := by
    simpa only [one_div_one] using summable_dual_nonzero L one_pos
  have hlim : Tendsto
      (fun s : ℝ ↦ ∑' w : ↥{w : D | w ≠ 0}, gaussianWeight (1 / s) (w : E))
      atTop (𝓝 (∑' _ : ↥{w : D | w ≠ 0}, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun w ↦ ?_) ?_
    · simp_rw [gaussianWeight_one_div]
      have hnorm : 0 < ‖(w : E)‖ := norm_pos_iff.mpr fun h0 ↦ w.property (Subtype.ext h0)
      have hc : -Real.pi * ‖(w : E)‖ ^ 2 < 0 :=
        mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) (sq_pos_of_pos hnorm)
      have hexp : Tendsto (fun s : ℝ ↦ -Real.pi * ‖(w : E)‖ ^ 2 * s ^ 2) atTop atBot :=
        (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).const_mul_atTop_of_neg hc
      exact Real.tendsto_exp_atBot.comp hexp
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs w
      rw [Real.norm_of_nonneg (gaussianWeight_pos _ _).le]
      have hle : 1 / s ≤ 1 := by
        simpa only [one_div_one] using one_div_le_one_div_of_le one_pos hs
      exact gaussianWeight_le_of_le (one_div_pos.mpr (zero_lt_one.trans_le hs)) hle (w : E)
  rw [tsum_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  exact (gaussianMass_zero_sub_one_eq_tsum D (1 / s) (one_div_pos.mpr hs)).symm

private theorem nonempty_smoothingSet {ε : ℝ} (hε : 0 < ε) :
    {s : ℝ | 0 < s ∧
      gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (1 / s) 0 - 1 ≤
        ε}.Nonempty := by
  have hev := (tendsto_dualMass_atTop L).eventually (gt_mem_nhds hε)
  obtain ⟨s, hs, hle⟩ := ((eventually_gt_atTop (0 : ℝ)).and hev).exists
  exact ⟨s, hs, hle.le⟩

private theorem exists_pos_lt_dualMass [Nontrivial E] (ε : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → s ≤ δ →
      ε < gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (1 / s) 0 - 1 := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have : DiscreteTopology D := discreteTopology_dualSubmodule L
  obtain ⟨w₀, hw₀⟩ := exists_dual_ne_zero L
  have hnorm₀ : 0 < ‖(w₀ : E)‖ := norm_pos_iff.mpr fun h0 ↦ hw₀ (Subtype.ext h0)
  -- The multiples `k • w₀`, `k < N`, each have weight at least `1 / 2` at width `1 / δ`.
  let N : ℕ := ⌊2 * ε⌋₊ + 3
  have hN : 2 * ε + 2 < N := by
    dsimp only [N]
    cast_linarith [Nat.lt_floor_add_one (2 * ε)]
  let δ := 1 / (3 * N * ‖(w₀ : E)‖)
  have hδ : 0 < δ := by positivity
  have hδN : δ * (3 * N * ‖(w₀ : E)‖) = 1 := one_div_mul_cancel (by positivity)
  refine ⟨δ, hδ, fun s hs hsδ ↦ lt_of_lt_of_le ?_ (dualMass_antitone L hs hsδ)⟩
  have hnorm (k : ℕ) : ‖((k • w₀ : D) : E)‖ = k * ‖(w₀ : E)‖ := by
    rw [AddSubmonoidClass.coe_nsmul, RCLike.norm_nsmul ℝ, nsmul_eq_mul]
  have hinj : Function.Injective fun k : Fin N ↦ (k : ℕ) • w₀ := fun a b h ↦ by
    have := congrArg (fun z : D ↦ ‖(z : E)‖) h
    simp only [hnorm] at this
    exact Fin.ext (by exact_mod_cast mul_right_cancel₀ hnorm₀.ne' this)
  have hterm (k : Fin N) : 1 / 2 ≤ gaussianWeight (1 / δ) ((((k : ℕ) • w₀ : D) : E) - 0) := by
    rw [sub_zero, gaussianWeight_one_div, hnorm]
    have hk : (k : ℝ) * ‖(w₀ : E)‖ * δ ≤ 1 / 3 := by
      cast_nlinarith [k.isLt.le, show 0 ≤ ‖(w₀ : E)‖ * δ by positivity]
    nlinarith [Real.add_one_le_exp (-Real.pi * ((k : ℝ) * ‖(w₀ : E)‖) ^ 2 * δ ^ 2),
      Real.pi_lt_four, pow_le_pow_left₀ (by positivity) hk 2, Real.pi_pos]
  have := Summable.tsum_le_tsum_of_inj (f := fun _ : Fin N ↦ (1 / 2 : ℝ))
    (g := fun z : D ↦ gaussianWeight (1 / δ) ((z : E) - 0)) _ hinj
    (fun _ _ ↦ (gaussianWeight_pos _ _).le) hterm Summable.of_finite
    (summable_gaussianWeight D _ (by positivity) 0)
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at this
  unfold gaussianMass
  linarith

/-- For a full-rank discrete lattice in positive dimension, the smoothing parameter is strictly
positive at every positive error `ε > 0`. -/
theorem smoothingParameter_pos [Nontrivial E] {ε : ℝ} (hε : 0 < ε) :
    0 < smoothingParameter L ε := by
  obtain ⟨δ, hδ, hgt⟩ := exists_pos_lt_dualMass L ε
  have hle : δ ≤ smoothingParameter L ε := by
    refine le_csInf (nonempty_smoothingSet L hε) ?_
    rintro s ⟨hs, hmass⟩
    by_contra hlt
    exact (hgt s hs (le_of_not_ge hlt)).not_ge hmass
  exact hδ.trans_le hle

/-- In positive dimension, the smoothing parameter attains the defining inequality of
[MicciancioRegev2007], Definition 3.1 with exact equality: `ρ_{1 / η_ε(L)}(L* \ {0}) = ε`. -/
theorem gaussianMass_dual_smoothingParameter [Nontrivial E] {ε : ℝ} (hε : 0 < ε) :
    gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L)
      (1 / smoothingParameter L ε) 0 - 1 = ε := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  let S := {s : ℝ | 0 < s ∧ gaussianMass D (1 / s) 0 - 1 ≤ ε}
  let s₀ := smoothingParameter L ε
  have hs₀ : 0 < s₀ := smoothingParameter_pos L hε
  have hne : S.Nonempty := nonempty_smoothingSet L hε
  have hlim := (continuousAt_dualMass L hs₀).tendsto
  apply le_antisymm
  · refine le_of_tendsto (hlim.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun s (hs : s ∈ Set.Ioi s₀) ↦ ?_)
    obtain ⟨s', hs'S, hs's⟩ := exists_lt_of_csInf_lt hne (show sInf S < s from hs)
    exact (dualMass_antitone L hs'S.1 hs's.le).trans hs'S.2
  · refine ge_of_tendsto (hlim.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT hs₀) fun s hs ↦ ?_)
    by_contra! h
    exact (csInf_le (⟨0, fun _ h ↦ h.1.le⟩ : BddBelow S) ⟨hs.1, h.le⟩).not_gt hs.2

/-- Exact upper-bound characterization of `η_ε(L)` in terms of the nonzero dual Gaussian mass,
valid in all dimensions (including dimension zero) for all `s > 0` and `ε > 0`. -/
theorem smoothingParameter_le_iff {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    smoothingParameter L ε ≤ s ↔
      gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (1 / s) 0 - 1 ≤ ε := by
  refine ⟨fun hle ↦ ?_, smoothingParameter_le_of_dual_mass_le L hs⟩
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · rw [dualMass_eq_zero_of_subsingleton L s]
    exact hε.le
  · have hpos := smoothingParameter_pos L hε
    have hat := gaussianMass_dual_smoothingParameter L hε
    exact (dualMass_antitone L hpos hle).trans hat.le

/-- Exact lower-bound characterization of `η_ε(L)` in terms of the nonzero dual Gaussian mass,
valid in all dimensions (including dimension zero) for all `s > 0` and `ε > 0`. -/
theorem le_smoothingParameter_iff {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) :
    s ≤ smoothingParameter L ε ↔
      ε ≤ gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (1 / s) 0 - 1 := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · rw [smoothingParameter_eq_zero_of_subsingleton L hε.le, dualMass_eq_zero_of_subsingleton L s]
    exact ⟨fun h ↦ absurd h (not_le_of_gt hs), fun h ↦ absurd h (not_le_of_gt hε)⟩
  · have hpos := smoothingParameter_pos L hε
    have hat := gaussianMass_dual_smoothingParameter L hε
    constructor
    · intro hle
      exact hat.symm.le.trans (dualMass_antitone L hs hle)
    · intro hge
      by_contra hlt
      have hstrict := dualMass_strictAnti L hpos (lt_of_not_ge hlt)
      linarith

/-- The smoothing parameter is antitone in the error parameter `ε > 0` (in all dimensions). -/
theorem smoothingParameter_anti {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (h : ε₁ ≤ ε₂) :
    smoothingParameter L ε₂ ≤ smoothingParameter L ε₁ :=
  csInf_le_csInf ⟨0, fun _ hx ↦ hx.1.le⟩ (nonempty_smoothingSet L hε₁)
    fun _ hs ↦ ⟨hs.1, hs.2.trans h⟩

/-- In positive dimension, the smoothing parameter is strictly decreasing in `ε > 0`
([MicciancioRegev2007], §3, p. 10 of the author's copy). -/
theorem smoothingParameter_strictAnti [Nontrivial E] {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (h : ε₁ < ε₂) :
    smoothingParameter L ε₂ < smoothingParameter L ε₁ := by
  have hε₂ : 0 < ε₂ := hε₁.trans h
  have hpos₁ : 0 < smoothingParameter L ε₁ := smoothingParameter_pos L hε₁
  by_contra hge
  have hle : smoothingParameter L ε₁ ≤ smoothingParameter L ε₂ := le_of_not_gt hge
  have hm := dualMass_antitone L hpos₁ hle
  rw [gaussianMass_dual_smoothingParameter L hε₁, gaussianMass_dual_smoothingParameter L hε₂] at hm
  linarith

/-- Scaling a full-rank discrete lattice by a nonzero real scalar `c` scales its smoothing
parameter by `|c|` for every `ε > 0`. -/
theorem smoothingParameter_smul {c : ℝ} (hc : c ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    smoothingParameter (c • L) ε = |c| * smoothingParameter L ε := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  let S := {t : ℝ | 0 < t ∧ gaussianMass D (1 / t) 0 - 1 ≤ ε}
  have habs_pos : 0 < |c| := abs_pos.mpr hc
  have hset :
      {s : ℝ | 0 < s ∧
        gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) (c • L)) (1 / s) 0 - 1 ≤ ε} =
      |c| • S := by
    ext s
    rw [dualSubmodule_smul L hc]
    change (0 < s ∧ gaussianMass (c⁻¹ • D) (1 / s) 0 - 1 ≤ ε) ↔ s ∈ |c| • S
    have hmass : gaussianMass (c⁻¹ • D) (1 / s) 0 = gaussianMass D (1 / (s / |c|)) 0 := by
      have hw : |c⁻¹| * (1 / (s / |c|)) = 1 / s := by
        rw [abs_inv, one_div_div, ← mul_div_assoc, inv_mul_cancel₀ habs_pos.ne']
      simpa only [hw, smul_zero] using
        Cslib.ForMathlib.ZLattice.gaussianMass_smul_eq D (c⁻¹ • D) (inv_ne_zero hc)
          (Cslib.ForMathlib.ZLattice.smulSubmoduleEquiv D (c⁻¹ • D) (inv_ne_zero hc) rfl).toEquiv
          (fun _ ↦ rfl) (1 / (s / |c|)) 0
    rw [hmass, Set.mem_smul_set]
    constructor
    · rintro ⟨hs, hle⟩
      refine ⟨s / |c|, ⟨div_pos hs habs_pos, hle⟩, ?_⟩
      change |c| * (s / |c|) = s
      exact mul_div_cancel₀ s habs_pos.ne'
    · rintro ⟨t, ⟨ht, hle⟩, rfl⟩
      change 0 < |c| * t ∧ gaussianMass D (1 / (|c| * t / |c|)) 0 - 1 ≤ ε
      rw [mul_div_cancel_left₀ t habs_pos.ne']
      exact ⟨mul_pos habs_pos ht, hle⟩
  have hne : S.Nonempty := nonempty_smoothingSet L hε
  have hne' : (|c| • S).Nonempty := hne.smul_set
  have hbdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.le⟩
  have hbdd' : BddBelow (|c| • S) :=
    ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact mul_nonneg habs_pos.le ht.1.le⟩
  rw [smoothingParameter, smoothingParameter, hset]
  change sInf (|c| • S) = |c| * sInf S
  apply le_antisymm
  · rw [← div_le_iff₀' habs_pos]
    refine le_csInf hne fun t ht ↦ ?_
    rw [div_le_iff₀' habs_pos]
    exact csInf_le hbdd' ⟨t, ht, rfl⟩
  · refine le_csInf hne' ?_
    rintro _ ⟨t, ht, rfl⟩
    exact mul_le_mul_of_nonneg_left (csInf_le hbdd ht) habs_pos.le

private theorem exp_neg_three_pi_div_four_le_one_eighth :
    Real.exp (-3 * Real.pi / 4) ≤ 1 / 8 := by
  have h8 : (8 : ℝ) < Real.exp (3 * Real.pi / 4) := by
    rw [← Real.log_lt_iff_lt_exp (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    cast_linarith [Real.log_two_lt_d9, Real.pi_gt_three]
  rw [show -3 * Real.pi / 4 = -(3 * Real.pi / 4) by ring, Real.exp_neg]
  exact inv_le_of_inv_le₀ (by norm_num) (by linarith only [h8])

private theorem two_pow_mul_exp_le_half_pow_div {n s : ℕ} (hns : n ≤ s) (hs : 0 < s) :
    (2 : ℝ) ^ n * Real.exp (-3 * Real.pi * s / 4) ≤
      (1 / 2 : ℝ) ^ s / (1 + (1 / 2 : ℝ) ^ s) := by
  have hstep : (2 : ℝ) * Real.exp (-3 * Real.pi / 4) ≤ 1 / 4 := by
    linarith only [exp_neg_three_pi_div_four_le_one_eighth]
  have h2n : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ s := by
    gcongr
    norm_num
  have hpow : (2 : ℝ) ^ n * Real.exp (-3 * Real.pi * s / 4) ≤ (1 / 4 : ℝ) ^ s := by
    refine (mul_le_mul_of_nonneg_right h2n (Real.exp_pos _).le).trans ?_
    have hp := pow_le_pow_left₀ (by positivity) hstep s
    rw [mul_pow, ← Real.exp_natCast_mul] at hp
    convert hp using 3
    ring
  have hx : (1 / 2 : ℝ) ^ s ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) hs.ne'
  have h4 : (1 / 4 : ℝ) ^ s = (1 / 2) ^ s * (1 / 2) ^ s := by
    rw [← mul_pow]
    norm_num
  rw [le_div_iff₀ (by positivity)]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) s]

/-- Generalized Micciancio–Regev Lemma 3.2 ([MicciancioRegev2007], Lemma 3.2, pp. 10–11 of the
author's copy): for every full-rank discrete lattice `L` in a nontrivial finite-dimensional real
inner product space `E` and every `s ≥ finrank ℝ E`, `η_{2^{-s}}(L) ≤ √s / λ₁(L*)`. -/
theorem _root_.Cslib.ForMathlib.ZLattice.smoothingParameter_halfPow_le_sqrt_div_minimum_dual
    [Nontrivial E] {s : ℕ} (hs : finrank ℝ E ≤ s) :
    smoothingParameter L ((1 / 2 : ℝ) ^ s) ≤
      Real.sqrt s /
        minimum (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) := by
  have hspos : 0 < s := lt_of_lt_of_le Module.finrank_pos hs
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have : DiscreteTopology D := discreteTopology_dualSubmodule L
  have : IsZLattice ℝ D := isZLattice_dualSubmodule L
  have ha : 0 < minimum D := minimum_pos (ne_bot D)
  let r := Real.sqrt s / minimum D
  have hr : 0 < r := div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hspos)) ha
  have hgap : ∀ w : D, w ≠ 0 → minimum D ≤ ‖(w : E)‖ := fun w hw ↦
    minimum_le_norm w.property (fun h0 ↦ hw (Subtype.ext h0))
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hsq : r ^ 2 * minimum D ^ 2 = (s : ℝ) := by
    dsimp only [r]
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), div_mul_cancel₀ _ (sq_pos_of_pos ha).ne']
  have hwidth : 2 ^ finrank ℝ E * Real.exp (-3 * Real.pi * r ^ 2 * minimum D ^ 2 / 4) ≤
      (1 / 2 : ℝ) ^ s / (1 + (1 / 2 : ℝ) ^ s) := by
    rw [mul_assoc (-3 * Real.pi), hsq]
    exact two_pow_mul_exp_le_half_pow_div hs hspos
  have hdual := gaussianMass_dual_sub_one_le_of_gap L r hr (minimum D) ha hgap
    ((1 / 2 : ℝ) ^ s) (by positivity) hwidth
  exact smoothingParameter_le_of_dual_mass_le L hr hdual

/-- Micciancio–Regev ([MicciancioRegev2007], Lemma 3.2, pp. 10–11 of the author's copy):
for every full-rank discrete lattice `L` in a nontrivial finite-dimensional real inner product
space of dimension `n = finrank ℝ E ≥ 1`, `η_{2^{-n}}(L) ≤ √n / λ₁(L*)`. -/
theorem smoothingParameter_le_sqrt_div_minimum_dual [Nontrivial E] :
    smoothingParameter L ((1 / 2 : ℝ) ^ finrank ℝ E) ≤
      Real.sqrt (finrank ℝ E) /
        minimum (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) :=
  _root_.Cslib.ForMathlib.ZLattice.smoothingParameter_halfPow_le_sqrt_div_minimum_dual L le_rfl

/-- Lower bound on the smoothing parameter in terms of the dual first minimum: for every full-rank
discrete lattice `L` in a nontrivial finite-dimensional real inner product space and every `ε > 0`,
`√(ln(2 / ε) / π) / λ₁(L*) ≤ η_ε(L)` (nontrivial for `0 < ε < 2`; for `ε ≥ 2`, `ln(2 / ε) ≤ 0`
so the left-hand side is `0`). Follows directly from [MicciancioRegev2007], Definition 3.1
(p. 10 of the author's copy) by retaining a shortest nonzero dual pair `±w`. -/
theorem sqrt_log_div_minimum_dual_le_smoothingParameter [Nontrivial E] {ε : ℝ} (hε : 0 < ε) :
    Real.sqrt (Real.log (2 / ε) / Real.pi) /
      minimum (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) ≤
      smoothingParameter L ε := by
  classical
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have : DiscreteTopology D := discreteTopology_dualSubmodule L
  have : IsZLattice ℝ D := isZLattice_dualSubmodule L
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hDne : D ≠ ⊥ := ne_bot D
  have hmin_pos : 0 < minimum D := minimum_pos hDne
  have hη_pos : 0 < smoothingParameter L ε := smoothingParameter_pos L hε
  obtain ⟨w, hwD, hw0, hwnorm⟩ := exists_norm_eq_minimum (L := D) hDne
  let η := smoothingParameter L ε
  have hat : gaussianMass D (1 / η) 0 - 1 = ε := gaussianMass_dual_smoothingParameter L hε
  rw [gaussianMass_zero_sub_one_eq_tsum D (1 / η) (one_div_pos.mpr hη_pos)] at hat
  let wp : ↥{z : D | z ≠ 0} := ⟨⟨w, hwD⟩, fun h ↦ hw0 (congrArg Subtype.val h)⟩
  let wn : ↥{z : D | z ≠ 0} := ⟨⟨-w, D.neg_mem hwD⟩, fun h ↦
    hw0 (neg_eq_zero.mp (congrArg Subtype.val h))⟩
  have hne : wp ≠ wn := by
    intro h
    have heq : w = -w := congrArg (fun z : ↥{z : D | z ≠ 0} ↦ (z.val : E)) h
    have h2 : (2 : ℝ) • w = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp heq
    exact hw0 ((smul_eq_zero.mp h2).resolve_left two_ne_zero)
  have hpair_le : ∑ z ∈ ({wp, wn} : Finset ↥{z : D | z ≠ 0}), gaussianWeight (1 / η) (z : E) ≤
      ε := by
    rw [← hat]
    exact (summable_dual_nonzero L hη_pos).sum_le_tsum {wp, wn}
      (fun _ _ ↦ (gaussianWeight_pos _ _).le)
  have hpair_eq :
      ∑ z ∈ ({wp, wn} : Finset ↥{z : D | z ≠ 0}), gaussianWeight (1 / η) (z : E) =
        2 * Real.exp (-Real.pi * (minimum D * η) ^ 2) := by
    rw [Finset.sum_pair hne]
    change gaussianWeight (1 / η) w + gaussianWeight (1 / η) (-w) = _
    rw [gaussianWeight_one_div, gaussianWeight_one_div, norm_neg, hwnorm, mul_pow, ← mul_assoc]
    ring
  rw [hpair_eq] at hpair_le
  have hexp_ge : 2 / ε ≤ Real.exp (Real.pi * (minimum D * η) ^ 2) := by
    rw [div_le_iff₀ hε]
    have hmul := mul_le_mul_of_nonneg_left hpair_le
      (Real.exp_pos (Real.pi * (minimum D * η) ^ 2)).le
    have hcancel : Real.exp (Real.pi * (minimum D * η) ^ 2) *
        (2 * Real.exp (-Real.pi * (minimum D * η) ^ 2)) = 2 := by
      rw [mul_left_comm, ← Real.exp_add]
      have h0 : Real.pi * (minimum D * η) ^ 2 + -Real.pi * (minimum D * η) ^ 2 = 0 := by ring
      rw [h0, Real.exp_zero, mul_one]
    linarith
  have hlog : Real.log (2 / ε) / Real.pi ≤ (minimum D * η) ^ 2 :=
    (div_le_iff₀' Real.pi_pos).mpr ((Real.log_le_iff_le_exp (div_pos two_pos hε)).mpr hexp_ge)
  have hsqrt : Real.sqrt (Real.log (2 / ε) / Real.pi) ≤ minimum D * η := by
    calc
      Real.sqrt (Real.log (2 / ε) / Real.pi) ≤ Real.sqrt ((minimum D * η) ^ 2) :=
        Real.sqrt_le_sqrt hlog
      _ = minimum D * η := Real.sqrt_sq (mul_nonneg hmin_pos.le hη_pos.le)
  exact (div_le_iff₀' hmin_pos).mpr hsqrt

end FullRank

end ZLattice

namespace Cslib.ForMathlib.ZLattice

open _root_.ZLattice

/-- Explicit 1-D smoothing-parameter upper bound `η_{2^{-k}}(ℤ) ≤ √(k + 2)`. -/
theorem smoothingParameter_intLatticeReal_halfPow_le (k : ℕ) :
    smoothingParameter intLatticeReal ((1 / 2 : ℝ) ^ k) ≤ Real.sqrt ((k : ℝ) + 2) := by
  have hs : 0 < Real.sqrt ((k : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
  have hexp : Real.exp (-3 * Real.pi * ((k : ℝ) + 2) / 4) ≤ (1 / 8 : ℝ) ^ (k + 2) := by
    rw [show -3 * Real.pi * ((k : ℝ) + 2) / 4 = ((k + 2 : ℕ) : ℝ) * (-3 * Real.pi / 4) by
      push_cast; ring, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_three_pi_div_four_le_one_eighth (k + 2)
  have hpow : (2 : ℝ) * (1 / 8 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ k / (1 + (1 / 2 : ℝ) ^ k) := by
    have h82 : (1 / 8 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have hle2 : (1 : ℝ) + (1 / 2 : ℝ) ^ k ≤ 2 := by
      linarith only [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
        (n := k)]
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [show (1 / 8 : ℝ) ^ (k + 2) = (1 / 64 : ℝ) * (1 / 8 : ℝ) ^ k by ring,
      h82, hle2, pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]
  have hwidth : 2 ^ Module.finrank ℝ ℝ *
      Real.exp (-3 * Real.pi * Real.sqrt ((k : ℝ) + 2) ^ 2 * (1 : ℝ) ^ 2 / 4) ≤
      ((1 / 2 : ℝ) ^ k) / (1 + (1 / 2 : ℝ) ^ k) := by
    rw [Module.finrank_self, pow_one, one_pow, mul_one, Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 2), hpow]
  exact smoothingParameter_le_of_dual_mass_le intLatticeReal hs
    (gaussianMass_dual_sub_one_le_of_gap intLatticeReal _ hs 1 one_pos
      (fun _ hw => one_le_norm_of_mem_dualSubmodule_intLatticeReal hw)
      ((1 / 2 : ℝ) ^ k) (by positivity) hwidth)

/-- Poisson-summation lower bound `1 / 2 ≤ η_ε(ℤ)` for every `0 < ε ≤ 1`. -/
theorem half_le_smoothingParameter_intLatticeReal {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (1 / 2 : ℝ) ≤ smoothingParameter intLatticeReal ε := by
  have hpois := gaussianMass_zero_poisson_eq intLatticeReal 2 (by norm_num)
  rw [Module.finrank_self, pow_one, covolume_intLatticeReal, div_one,
    dualSubmodule_intLatticeReal] at hpois
  have hge1 : 1 ≤ gaussianMass intLatticeReal (1 / 2) 0 := by
    linarith only [gaussianMass_zero_sub_one_nonneg intLatticeReal (1 / 2) (by norm_num)]
  refine (le_smoothingParameter_iff intLatticeReal (by norm_num) hε0).mpr ?_
  rw [dualSubmodule_intLatticeReal, show (1 : ℝ) / (1 / 2) = 2 by norm_num, hpois]
  linarith only [hge1, hε1]

/-- Unconditional 1-D dual-mass bound on `ℤ`: for every width `s ≥ 1`, the nonzero reciprocal-width
dual Gaussian mass satisfies `ρ_{1/s}(ℤ* \ {0}) ≤ 1 / 2`. -/
theorem gaussianMass_dual_intLatticeReal_sub_one_le_half {s : ℝ} (hs : 1 ≤ s) :
    gaussianMass
      (LinearMap.BilinForm.dualSubmodule (innerₗ ℝ) intLatticeReal) (1 / s) 0 - 1 ≤ 1 / 2 := by
  refine gaussianMass_dual_sub_one_le_of_gap intLatticeReal s (by linarith) 1 one_pos
    (fun _ hw => one_le_norm_of_mem_dualSubmodule_intLatticeReal hw)
    (1 / 2) (by norm_num) ?_
  have hs2 : 1 ≤ s ^ 2 := by nlinarith only [hs]
  have hexp : Real.exp (-3 * Real.pi * s ^ 2 * 1 ^ 2 / 4) ≤ 1 / 8 :=
    (Real.exp_le_exp.mpr (by nlinarith only [hs2, Real.pi_pos])).trans
      exp_neg_three_pi_div_four_le_one_eighth
  rw [Module.finrank_self, pow_one]
  linarith only [hexp]

end Cslib.ForMathlib.ZLattice
