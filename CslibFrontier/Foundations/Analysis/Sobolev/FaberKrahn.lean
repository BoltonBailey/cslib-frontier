/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import CslibFrontier.Foundations.Analysis.Sobolev.PolarizationHeatKernel
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Faber–Krahn Inequality for the Dirichlet Laplacian

Formalizes Krahn's Faber–Krahn inequality on `EuclideanSpace ℝ (Fin n)` for all `n : ℕ`
(including `n = 0` and `n = 1`) and arbitrary sets `Omega` with nonempty interior via
Brock–Solynin two-point polarization (`PolarizationHeatKernel`), Arzelà–Ascoli compactness,
Plancherel/heat-energy comparison, and `ContDiffBump` mollification (`dirichletFirstEig`,
`dirichletFirstEig_le_rayleigh`, `dirichletFirstEig_set_nonempty`, `faber_krahn_rayleigh_le`,
`faber_krahn_dirichletFirstEig`, `faber_krahn_dirichletFirstEig_of_open`).

* References: E. Krahn, *Math. Ann.* 94 (1925), pp. 97–100 (`n = 2`), and
  *Acta Comm. Univ. Dorpatensis* A IX.1 (1926), § 3, pp. 39–43 (`n ≥ 3`).
-/

public section

open scoped BigOperators Real RealInnerProductSpace FourierTransform ENNReal NNReal
  Convolution Topology SchwartzMap
open MeasureTheory

namespace Cslib.ForMathlib.Analysis

/-! ## Section 1: Compactness and Radially Nonincreasing Maximizer -/

section PolarizeMaximizer

/-- Zero-extension of a continuous function on `Metric.closedBall 0 R₀` to `EuclideanSpace`. -/
private noncomputable def extendZeroBall {n : ℕ} (R0 : ℝ)
    (g : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0, ℝ))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  open Classical in
  if hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0 then g ⟨x, hx⟩ else 0

private lemma extendZeroBall_of_mem {n : ℕ} {R0 : ℝ}
    (g : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0, ℝ)) {x}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0) :
    extendZeroBall R0 g x = g ⟨x, hx⟩ := by
  classical
  simp [extendZeroBall, hx]

private lemma extendZeroBall_of_notMem {n : ℕ} {R0 : ℝ}
    (g : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0, ℝ)) {x}
    (hx : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0) :
    extendZeroBall R0 g x = 0 := by
  classical
  simp [extendZeroBall, hx]

private lemma extendZeroBall_eq_zero_of_notMem_ball {n : ℕ} {R0 : ℝ}
    {g : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0, ℝ)}
    (hg : ∀ x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0,
      ‖(x : EuclideanSpace ℝ (Fin n))‖ = R0 → g x = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R0) :
    extendZeroBall R0 g x = 0 := by
  classical
  by_cases hmem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0
  · exact (extendZeroBall_of_mem g hmem).trans (hg ⟨x, hmem⟩ (le_antisymm
      (by simpa [Metric.mem_closedBall] using hmem) (by simpa [Metric.mem_ball] using hx)))
  · exact extendZeroBall_of_notMem g hmem

private lemma extendZeroBall_mk_eq {n : ℕ} {R0 : ℝ} {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh_c : Continuous h) (hh_s : ∀ x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R0, h x = 0) :
    extendZeroBall R0 (⟨fun x => h x, hh_c.comp continuous_subtypeVal⟩ :
      C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0, ℝ)) = h := funext fun x => by
  by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0
  · exact extendZeroBall_of_mem _ hx
  · exact (extendZeroBall_of_notMem _ hx).trans
      (hh_s x fun hm => hx (Metric.ball_subset_closedBall hm)).symm

private lemma extendZeroBall_dist_le {n : ℕ} {R0 : ℝ}
    (h g : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0, ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    |extendZeroBall R0 h x - extendZeroBall R0 g x| ≤ dist h g := by
  by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0
  · rw [extendZeroBall_of_mem h hx, extendZeroBall_of_mem g hx, ← Real.dist_eq]
    exact ContinuousMap.dist_apply_le_dist
      (⟨x, hx⟩ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0)
  · simp [extendZeroBall_of_notMem h hx, extendZeroBall_of_notMem g hx]

private lemma measurable_extendZeroBall {n : ℕ} {R0 : ℝ}
    (g : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0, ℝ)) :
    Measurable (extendZeroBall R0 g) := by
  classical
  intro s hs
  have hpre : extendZeroBall R0 g ⁻¹' s = Subtype.val '' (g ⁻¹' s) ∪
      if (0 : ℝ) ∈ s then (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0)ᶜ else ∅ := by
    ext x
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0
    · simp only [Set.mem_preimage, extendZeroBall_of_mem g hx, Set.mem_union, Set.mem_image,
        Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun h => Or.inl ⟨hx, h⟩, fun h => h.elim (·.2) fun hi => by
        split_ifs at hi <;> simp_all⟩
    · simp only [Set.mem_preimage, extendZeroBall_of_notMem g hx, Set.mem_union, Set.mem_image,
        Subtype.exists, exists_and_right, exists_eq_right, hx]
      split_ifs with h0 <;> simp [hx, h0]
  rw [hpre]
  exact ((Metric.isClosed_closedBall.isClosedEmbedding_subtypeVal.measurableEmbedding
    ).measurableSet_image.mpr (g.continuous.measurable hs)).union
    (by split_ifs; exacts [measurableSet_closedBall.compl, MeasurableSet.empty])

private lemma integrable_closedBall_const {n : ℕ} (R0 C : ℝ) :
    Integrable ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0).indicator fun _ => C) :=
  (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const (hs := measure_closedBall_lt_top.ne))

private lemma integrable_of_bdd_closedBall {n : ℕ} (R0 C : ℝ)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh_m : AEStronglyMeasurable h)
    (hh_b : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0, ‖h x‖ ≤ C)
    (hh_s : ∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0, h x = 0) :
    Integrable h :=
  (integrable_closedBall_const R0 C).mono' hh_m (Filter.Eventually.of_forall fun x => by
    by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0
    · simpa [hx] using hh_b x hx
    · simp [hx, hh_s x hx])

private lemma norm_integral_closedBall_le {n : ℕ} (R0 C : ℝ) {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hF_le : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0, ‖F x‖ ≤ C)
    (hF_zero : ∀ x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0, F x = 0) :
    ‖∫ x : EuclideanSpace ℝ (Fin n), F x‖ ≤
      C * volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0) := by
  have hle := norm_integral_le_of_norm_le (f := F) (integrable_closedBall_const R0 C)
    (Filter.Eventually.of_forall fun x => by
      by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0
      · rw [Set.indicator_of_mem hx]
        exact hF_le x hx
      · rw [Set.indicator_of_notMem hx, hF_zero x hx, norm_zero])
  rwa [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_comm] at hle

/-- Extending a boundary-vanishing Lipschitz map on `Metric.closedBall 0 R₀` by zero preserves
`LipschitzWith L`. -/
private theorem extendZeroBall_lipschitzWith {n : ℕ} {R0 : ℝ} {L : ℝ≥0}
    {g : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0, ℝ)} (hg_lip : LipschitzWith L g)
    (hg_bdry : ∀ x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0,
      ‖(x : EuclideanSpace ℝ (Fin n))‖ = R0 → g x = 0) :
    LipschitzWith L (extendZeroBall R0 g) := by
  let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0
  have hcross (x y : EuclideanSpace ℝ (Fin n)) (hx : x ∈ K) (hy : y ∉ K) :
      |g ⟨x, hx⟩| ≤ (L : ℝ) * dist x y := by
    obtain ⟨t, ht, hn⟩ := intermediate_value_Icc zero_le_one (by fun_prop : Continuous fun
      t : ℝ => ‖(1 - t) • x + t • y‖).continuousOn ⟨by simpa [K] using hx, (lt_of_not_ge
        (by simpa [K] using hy : ¬‖y‖ ≤ R0)).le.trans_eq (by simp)⟩
    have hz : (1 - t) • x + t • y ∈ K := by simpa [K] using hn.le
    have hs := lipschitzWith_iff_dist_le_mul.mp hg_lip ⟨x, hx⟩ ⟨_, hz⟩
    rw [hg_bdry ⟨_, hz⟩ hn, Real.dist_eq, sub_zero] at hs
    refine hs.trans (mul_le_mul_of_nonneg_left (show dist (⟨x, hx⟩ : K) ⟨_, hz⟩ ≤ dist x y from
      ?_) L.coe_nonneg)
    change ‖x - ((1 - t) • x + t • y)‖ ≤ ‖x - y‖
    rw [show x - ((1 - t) • x + t • y) = t • (x - y) by rw [sub_smul, one_smul, smul_sub]; abel,
      norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
  by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
  · rw [extendZeroBall_of_mem g hx, extendZeroBall_of_mem g hy]
    exact lipschitzWith_iff_dist_le_mul.mp hg_lip ⟨x, hx⟩ ⟨y, hy⟩
  · simpa [extendZeroBall_of_mem g hx, extendZeroBall_of_notMem g hy, Real.dist_eq] using
      hcross x y hx hy
  · simpa [extendZeroBall_of_notMem g hx, extendZeroBall_of_mem g hy, Real.dist_eq, abs_neg,
      dist_comm] using hcross y x hy hx
  · simp [extendZeroBall_of_notMem g hx, extendZeroBall_of_notMem g hy,
      mul_nonneg L.coe_nonneg dist_nonneg]

private lemma extendZeroBall_bdd_of_mem_Icc {n : ℕ} {R0 M : ℝ} (hM : 0 ≤ M)
    {g : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0, ℝ)}
    (hg_range : ∀ x, g x ∈ Set.Icc 0 M) (x : EuclideanSpace ℝ (Fin n)) :
    ‖extendZeroBall R0 g x‖ ≤ M := by
  by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0
  · rw [extendZeroBall_of_mem g hx, Real.norm_of_nonneg (hg_range ⟨x, hx⟩).1]
    exact (hg_range ⟨x, hx⟩).2
  · simpa [extendZeroBall_of_notMem g hx] using hM

private lemma extendZeroBall_nonneg {n : ℕ} {R0 : ℝ}
    {g : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0, ℝ)}
    (hg : ∀ x, 0 ≤ g x) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ extendZeroBall R0 g x := by
  by_cases hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0
  · exact (extendZeroBall_of_mem g hx).symm ▸ hg ⟨x, hx⟩
  · exact (extendZeroBall_of_notMem g hx).symm ▸ le_rfl

/-- Extending continuous maps on `Metric.closedBall 0 R₀` by zero is continuous for the `L²`
energy on bounded nonnegative functions. -/
private theorem continuous_integral_sq_extendZeroBall {n : ℕ} {R0 M : ℝ} (hM : 0 ≤ M) :
    ContinuousOn (fun g : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0, ℝ) =>
        ∫ x : EuclideanSpace ℝ (Fin n), (extendZeroBall R0 g x) ^ 2)
      {g | ∀ x, g x ∈ Set.Icc 0 M} := by
  refine (lipschitzOnWith_iff_dist_le_mul (K := ⟨2 * M * volume.real
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0), by positivity⟩).mpr
      fun h hh g hg => ?_).continuousOn
  have hi (k : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0, ℝ))
      (hk : ∀ x, k x ∈ Set.Icc 0 M) :
      Integrable (fun x : EuclideanSpace ℝ (Fin n) => (extendZeroBall R0 k x) ^ 2) :=
    integrable_of_bdd_closedBall R0 (M ^ 2) ((measurable_extendZeroBall k).pow_const 2
      |>.aestronglyMeasurable) (fun x _ => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (by simpa [Real.norm_eq_abs] using extendZeroBall_bdd_of_mem_Icc hM hk x) 2)
      fun x hx => by simp [extendZeroBall_of_notMem k hx]
  rw [Real.dist_eq, ← Real.norm_eq_abs, ← integral_sub (hi h hh) (hi g hg)]
  refine (norm_integral_closedBall_le (n := n) R0 (2 * M * dist h g) (fun x _ => ?_)
    fun x hx => by simp [extendZeroBall_of_notMem h hx, extendZeroBall_of_notMem g hx]).trans_eq
    (mul_right_comm (2 * M) (dist h g) _)
  rw [Real.norm_eq_abs, sq_sub_sq, abs_mul]
  have hhx : |extendZeroBall R0 h x| ≤ M := by
    simpa [Real.norm_eq_abs] using extendZeroBall_bdd_of_mem_Icc hM hh x
  have hgx : |extendZeroBall R0 g x| ≤ M := by
    simpa [Real.norm_eq_abs] using extendZeroBall_bdd_of_mem_Icc hM hg x
  exact mul_le_mul ((abs_add_le _ _).trans (by linarith)) (extendZeroBall_dist_le h g x)
    (abs_nonneg _) (by positivity)

/-- Extending continuous maps on `Metric.closedBall 0 R₀` by zero is continuous for
`heatEnergy t` on bounded functions vanishing on the sphere. -/
private theorem continuousOn_heatEnergy_extendZeroBall {n : ℕ} {R0 M t : ℝ} (ht : 0 < t)
    (hM : 0 ≤ M) :
    ContinuousOn (fun g : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0, ℝ) =>
        heatEnergy t (extendZeroBall R0 g))
      {g | (∀ x, g x ∈ Set.Icc 0 M) ∧ ∀ x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0,
        ‖(x : EuclideanSpace ℝ (Fin n))‖ = R0 → g x = 0} := by
  let V := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R0)
  refine (lipschitzOnWith_iff_dist_le_mul (K := ⟨2 * M * (4 * Real.pi * t) ^ (-(n : ℝ) / 2) *
      V ^ 2, by positivity [Real.pi_pos]⟩).mpr fun h hh g hg => ?_).continuousOn
  have hb := abs_heatEnergy_sub_heatEnergy_le ht (measurable_extendZeroBall h)
    (measurable_extendZeroBall g) (extendZeroBall_bdd_of_mem_Icc hM hh.1)
    (extendZeroBall_bdd_of_mem_Icc hM hg.1) (fun _ => extendZeroBall_eq_zero_of_notMem_ball hh.2)
    (fun _ => extendZeroBall_eq_zero_of_notMem_ball hg.2) (extendZeroBall_dist_le h g)
  rw [Real.dist_eq]
  exact hb.trans_eq (show 2 * M * dist h g * (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * V ^ 2 =
    (2 * M * (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * V ^ 2) * dist h g by ring)

/-- Bounded `L`-Lipschitz continuous functions on `Metric.closedBall 0 R₀` vanishing on the
sphere form a compact set. -/
private theorem isCompact_closedBall_Icc_lipschitz {n : ℕ} (R0 M : ℝ) (L : ℝ≥0) :
    IsCompact {g : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0, ℝ) | (∀ x, g x ∈
      Set.Icc 0 M) ∧ (∀ x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0,
        ‖(x : EuclideanSpace ℝ (Fin n))‖ = R0 → g x = 0) ∧ LipschitzWith L g} := by
  let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0
  have hev (x : K) : Continuous fun g : C(K, ℝ) => g x := (lipschitzWith_iff_dist_le_mul
    (K := 1).mpr fun g h => by simpa using ContinuousMap.dist_apply_le_dist x).continuous
  have hcl : IsClosed {g : C(K, ℝ) | (∀ x, g x ∈ Set.Icc (0 : ℝ) M) ∧
      (∀ x : K, ‖(x : EuclideanSpace ℝ (Fin n))‖ = R0 → g x = 0) ∧ LipschitzWith L g} := by
    rw [show {g : C(K, ℝ) | (∀ x, g x ∈ Set.Icc (0 : ℝ) M) ∧ (∀ x : K,
          ‖(x : EuclideanSpace ℝ (Fin n))‖ = R0 → g x = 0) ∧ LipschitzWith L g} =
        (⋂ x : K, (fun g : C(K, ℝ) => g x) ⁻¹' Set.Icc (0 : ℝ) M) ∩ ((⋂ x : K, ⋂ _ :
          ‖(x : EuclideanSpace ℝ (Fin n))‖ = R0, (fun g : C(K, ℝ) => g x) ⁻¹' {(0 : ℝ)}) ∩
          ⋂ x, ⋂ y, {g : C(K, ℝ) | dist (g x) (g y) ≤ (L : ℝ) * dist x y}) by
      ext g; simp [lipschitzWith_iff_dist_le_mul]]
    exact (isClosed_iInter fun x => isClosed_Icc.preimage (hev x)).inter ((isClosed_iInter fun x =>
      isClosed_iInter fun _ => isClosed_singleton.preimage (hev x)).inter (isClosed_iInter fun x =>
      isClosed_iInter fun y => isClosed_le ((hev x).dist (hev y)) continuous_const))
  let e := ContinuousMap.isometryEquivBoundedOfCompact K ℝ
  rw [← e.toHomeomorph.isCompact_image]
  refine BoundedContinuousFunction.arzela_ascoli₂ (Set.Icc 0 M) isCompact_Icc _
    (e.toHomeomorph.isClosed_image.mpr hcl) (fun _ x ⟨g, hg, hfg⟩ => hfg ▸ hg.1 x) fun x0 =>
    Metric.equicontinuousAt_iff.mpr fun ε hε => ⟨ε / ((L : ℝ) + 1), div_pos hε (by positivity),
      fun x hx ⟨_, ⟨g, hg, rfl⟩⟩ => ((lipschitzWith_iff_dist_le_mul.mp hg.2.2 x0 x).trans
        (mul_le_mul_of_nonneg_left (dist_comm x0 x ▸ hx.le) L.coe_nonneg)).trans_lt (by
          rw [show (L : ℝ) * (ε / ((L : ℝ) + 1)) = ε * ((L : ℝ) / ((L : ℝ) + 1)) by ring]
          exact mul_lt_of_lt_one_right hε ((div_lt_one (by positivity)).mpr
            (by linarith [L.coe_nonneg])))⟩

/-- Continuous functions on `Metric.closedBall 0 R₀` whose positive superlevel sets have volume at
most `volume (Metric.ball 0 R)` form a closed set. -/
private theorem isClosed_superlevel_volume_le {n : ℕ} (R R0 : ℝ) :
    IsClosed {g : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0, ℝ) |
      ∀ s : ℝ, 0 < s → volume {x : EuclideanSpace ℝ (Fin n) | s < extendZeroBall R0 g x} ≤
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)} := by
  rw [← closure_subset_iff_isClosed]
  intro g hg s hs
  let A (m : ℕ) := {x : EuclideanSpace ℝ (Fin n) | s + 1 / ((m : ℝ) + 1) < extendZeroBall R0 g x}
  have hA : {x : EuclideanSpace ℝ (Fin n) | s < extendZeroBall R0 g x} = ⋃ m : ℕ, A m := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A]
    exact ⟨fun hx => let ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hx); ⟨m, by linarith⟩,
      fun ⟨m, hm⟩ => by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]⟩
  have hmono : Monotone A := fun i j hij x hx =>
    lt_of_le_of_lt (by gcongr : s + 1 / ((j : ℝ) + 1) ≤ s + 1 / ((i : ℝ) + 1)) hx
  rw [hA, hmono.measure_iUnion]
  refine iSup_le fun m => ?_
  obtain ⟨h, hhS, hgh⟩ := Metric.mem_closure_iff.mp hg (1 / ((m : ℝ) + 1)) (by positivity)
  refine (measure_mono fun x hx => ?_).trans (hhS s hs)
  simp only [Set.mem_ofPred_eq, A] at hx ⊢
  by_cases hm : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0
  · rw [extendZeroBall_of_mem h hm]
    rw [extendZeroBall_of_mem g hm, one_div] at hx
    linarith [abs_lt.mp (by simpa [Real.dist_eq] using
      (ContinuousMap.dist_apply_le_dist ⟨x, hm⟩).trans_lt hgh)]
  · exact absurd (lt_trans (by positivity) (extendZeroBall_of_notMem g hm ▸ hx)) (lt_irrefl _)

/-- The Gaussian-weighted integral of `extendZeroBall R₀ g` depends continuously on `g`. -/
private theorem continuous_gaussianMoment_extendZeroBall {n : ℕ} (R0 : ℝ) :
    Continuous (fun g : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0, ℝ) =>
      ∫ x : EuclideanSpace ℝ (Fin n), extendZeroBall R0 g x * Real.exp (-‖x‖ ^ 2)) := by
  let V := volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0)
  have hexp (x : EuclideanSpace ℝ (Fin n)) : Real.exp (-‖x‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  have hPhi (g : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0, ℝ)) :
      Integrable (fun x => extendZeroBall R0 g x * Real.exp (-‖x‖ ^ 2)) :=
    integrable_of_bdd_closedBall R0 ‖g‖ ((measurable_extendZeroBall g).mul
      (by fun_prop)).aestronglyMeasurable (fun x hx => by
        rw [extendZeroBall_of_mem g hx, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hexp x)).trans
          (g.norm_coe_le_norm ⟨x, hx⟩)) fun x hx => by simp [extendZeroBall_of_notMem g hx]
  refine (lipschitzWith_iff_dist_le_mul (K := ⟨V, ENNReal.toReal_nonneg⟩).mpr fun g2 g1 =>
    ?_).continuous
  rw [Real.dist_eq, ← Real.norm_eq_abs, ← integral_sub (hPhi g2) (hPhi g1)]
  simp_rw [← sub_mul]
  refine (norm_integral_closedBall_le (n := n) R0 (dist g2 g1) (fun x _ => by
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hexp x)).trans (extendZeroBall_dist_le g2 g1 x))
    fun x hx => by simp [extendZeroBall_of_notMem g2 hx, extendZeroBall_of_notMem g1 hx]).trans_eq
    (mul_comm _ V)

/-- Strict increase of the Gaussian-weighted integral under two-point polarization when
`‖x‖ < ‖y‖` and `g x < g y`. -/
private theorem polarize_gaussian_integral_gt_of_norm_lt {n : ℕ} {R0 : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ z, 0 ≤ g z)
    (hg_supp : ∀ z ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R0, g z = 0)
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : ‖x‖ < ‖y‖) (hgxy : g x < g y) :
    ∃ (u : EuclideanSpace ℝ (Fin n)) (c : ℝ), ‖u‖ = 1 ∧ c < 0 ∧
      ∫ z : EuclideanSpace ℝ (Fin n), g z * Real.exp (-‖z‖ ^ 2) <
        ∫ z : EuclideanSpace ℝ (Fin n), polarize u c g z * Real.exp (-‖z‖ ^ 2) := by
  obtain ⟨u, c, hu, hc, hxH, hrefl⟩ := exists_halfSpace_reflect_eq_of_norm_lt hxy
  have hx_gt : c < ⟪x, u⟫ := (lt_or_eq_of_le (show c ≤ ⟪x, u⟫ from hxH)).resolve_right fun h =>
    lt_irrefl _ ((hrefl.symm.trans
      ((halfSpaceReflect_eq_self_iff (by rintro rfl; simp at hu)).mpr h.symm)) ▸ hxy)
  let pg : EuclideanSpace ℝ (Fin n) → ℝ := polarize u c g
  have hpg_cont : Continuous pg := polarize_continuous c hg_cont
  have hpg_supp : ∀ z ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R0, pg z = 0 :=
    fun _ hz => polarize_eq_zero_of_notMem_ball hu hc.le hg_nn hg_supp hz
  have int_w : ∀ {h : EuclideanSpace ℝ (Fin n) → ℝ}, Continuous h →
      (∀ z ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R0, h z = 0) →
      Integrable (fun z => h z * Real.exp (-‖z‖ ^ 2)) := fun hh_c hh_s =>
    (hh_c.mul (Real.continuous_exp.comp
        (continuous_norm.pow 2).neg)).integrable_of_hasCompactSupport
      ((HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R0) fun z hz =>
        Metric.ball_subset_closedBall (not_imp_comm.mp (hh_s z) hz)).mul_right)
  let U : Set (EuclideanSpace ℝ (Fin n)) := {z | c < ⟪z, u⟫}
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_id.inner continuous_const)
  let D : EuclideanSpace ℝ (Fin n) → ℝ := fun z =>
    (pg z - g z) * (Real.exp (-‖z‖ ^ 2) - Real.exp (-‖halfSpaceReflect u c z‖ ^ 2))
  have hD_cont : Continuous D := (hpg_cont.sub hg_cont).mul
    ((Real.continuous_exp.comp (continuous_norm.pow 2).neg).sub
      (Real.continuous_exp.comp ((halfSpaceReflect_continuous u c).norm.pow 2).neg))
  have hp1 z (hz : z ∈ U) : 0 ≤ pg z - g z := sub_nonneg.mpr (by
    rw [show pg z = _ from polarize_mem_halfSpace (le_of_lt (show c < ⟪z, u⟫ from hz))]
    exact le_max_left _ _)
  have hp2 z (hz : z ∈ U) :
      0 ≤ Real.exp (-‖z‖ ^ 2) - Real.exp (-‖halfSpaceReflect u c z‖ ^ 2) :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr
      (neg_le_neg (norm_sq_lt_norm_sq_halfSpaceReflect hu hc hz).le))
  have hD_nn : ∀ z ∈ U, 0 ≤ D z := fun z hz => mul_nonneg (hp1 z hz) (hp2 z hz)
  have hDx_pos : 0 < D x := mul_pos (sub_pos.mpr <| by
      rw [show pg x = _ from polarize_mem_halfSpace hxH, hrefl, max_eq_right hgxy.le]
      exact hgxy)
    (sub_pos.mpr (Real.exp_lt_exp.mpr
      (neg_lt_neg (norm_sq_lt_norm_sq_halfSpaceReflect hu hc hx_gt))))
  have hD_int : IntegrableOn D U := by
    refine (int_w hpg_cont hpg_supp).integrableOn.mono' hD_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hU_open.measurableSet] with z hz
    dsimp only [D]
    rw [Real.norm_of_nonneg (mul_nonneg (hp1 z hz) (hp2 z hz))]
    exact mul_le_mul (sub_le_self _ (hg_nn z)) (sub_le_self _ (Real.exp_pos _).le) (hp2 z hz)
      (polarize_nonneg hg_nn z)
  exact ⟨u, c, hu, hc, sub_pos.mp ((polarize_weighted_integral_sub hu c
      (int_w hg_cont hg_supp) (int_w hpg_cont hpg_supp)).trans_gt
    ((setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem hU_open.measurableSet hD_nn) hD_int).mpr
      ((hD_cont.isOpen_support.inter hU_open).measure_pos volume ⟨x, hDx_pos.ne', hx_gt⟩)))⟩

/-- A continuous radially nonincreasing nonnegative function whose positive superlevel sets have
volume at most `volume (Metric.ball 0 R)` vanishes outside `Metric.ball 0 R`. -/
private theorem eq_zero_of_radially_antitone_of_volume_le {n : ℕ} {R : ℝ} (hR : 0 < R)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ z, 0 ≤ g z)
    (hradial : ∀ x y : EuclideanSpace ℝ (Fin n), ‖x‖ < ‖y‖ → g y ≤ g x)
    (hvol : ∀ s : ℝ, 0 < s → volume {z : EuclideanSpace ℝ (Fin n) | s < g z} ≤
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    {x : EuclideanSpace ℝ (Fin n)} (hxR : R ≤ ‖x‖) : g x = 0 := by
  by_contra hne
  have hgx_pos : 0 < g x := lt_of_le_of_ne (hg_nn x) (Ne.symm hne)
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hR hxR
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [Subsingleton.elim x 0] at hx_pos
  obtain ⟨δ, hδ, hcont_x⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (g x / 2)
    (half_pos hgx_pos)
  let y : EuclideanSpace ℝ (Fin n) := (1 + δ / (2 * ‖x‖)) • x
  have hy_norm : ‖y‖ = ‖x‖ + δ / 2 := by
    simp only [y, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + δ / (2 * ‖x‖))]
    field_simp [hx_pos.ne']
  have hxy_dist : dist y x < δ := by
    rw [dist_eq_norm, show y - x = (δ / (2 * ‖x‖)) • x by simp only [y, add_smul, one_smul]; abel,
      norm_smul, Real.norm_of_nonneg (by positivity),
      show δ / (2 * ‖x‖) * ‖x‖ = δ / 2 by field_simp [hx_pos.ne']]
    linarith
  have hgy : g x / 2 < g y := by
    have := abs_lt.mp (by simpa [Real.dist_eq] using hcont_x hxy_dist)
    linarith
  have hsub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ‖y‖ ⊆ {z | g x / 2 < g z} :=
    fun z hz => lt_of_lt_of_le hgy (hradial z y (by simpa [Metric.mem_ball] using hz))
  have hvol_ball := (measure_mono hsub).trans (hvol (g x / 2) (half_pos hgx_pos))
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn0⟩⟩
  rw [Measure.addHaar_ball volume 0 (norm_nonneg y), Measure.addHaar_ball volume 0 hR.le,
    finrank_euclideanSpace, Fintype.card_fin] at hvol_ball
  exact not_lt_of_ge hvol_ball (ENNReal.mul_lt_mul_left
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
    measure_ball_lt_top.ne ((ENNReal.ofReal_lt_ofReal_iff (pow_pos (by linarith) n)).mpr
      (pow_lt_pow_left₀ (by linarith) hR.le hn0)))

/-- If a Lipschitz nonnegative function `g` vanishing outside `Metric.ball 0 R₀` fails to be
radially nonincreasing, two-point polarization preserves its range, Lipschitz constant, support
ball, superlevel volumes, `L²` energy, and heat energies while strictly increasing its Gaussian
moment. -/
private theorem exists_polarize_heatEnergy_le_gaussian_lt {n : ℕ} {R R0 M : ℝ} {L : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_lip : LipschitzWith L g) (hg_nn : ∀ z, 0 ≤ g z)
    (hg_le : ∀ z, g z ≤ M)
    (hg_supp : ∀ z ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R0, g z = 0)
    (hg_vol : ∀ s : ℝ, 0 < s → volume {z : EuclideanSpace ℝ (Fin n) | s < g z} ≤
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R))
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : ‖x‖ < ‖y‖) (hgxy : g x < g y) :
    ∃ pg : EuclideanSpace ℝ (Fin n) → ℝ, (∀ z, pg z ∈ Set.Icc 0 M) ∧ LipschitzWith L pg ∧
      (∀ z ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R0, pg z = 0) ∧ (∀ s : ℝ, 0 < s →
        volume {z : EuclideanSpace ℝ (Fin n) | s < pg z} ≤
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)) ∧
      (∫ z : EuclideanSpace ℝ (Fin n), (pg z) ^ 2 = ∫ z : EuclideanSpace ℝ (Fin n), (g z) ^ 2) ∧
      (∀ t : ℝ, 0 < t → heatEnergy t g ≤ heatEnergy t pg) ∧
      ∫ z : EuclideanSpace ℝ (Fin n), g z * Real.exp (-‖z‖ ^ 2) <
        ∫ z : EuclideanSpace ℝ (Fin n), pg z * Real.exp (-‖z‖ ^ 2) := by
  obtain ⟨u, c, hu, hc, hgt⟩ :=
    polarize_gaussian_integral_gt_of_norm_lt hg_lip.continuous hg_nn hg_supp hxy hgxy
  exact ⟨polarize u c g, polarize_mem_Icc fun w => ⟨hg_nn w, hg_le w⟩, polarize_lipschitzWith hu
    c hg_lip, fun _ hz => polarize_eq_zero_of_notMem_ball hu hc.le hg_nn hg_supp hz,
    fun s hs => (volume_polarize_gt hu c hg_lip.continuous.measurable s).symm ▸ hg_vol s hs,
    integral_polarize_sq hu c hg_lip.continuous.measurable (integrable_of_bdd_closedBall R0 (M ^ 2)
      (hg_lip.continuous.pow 2).aestronglyMeasurable (fun z _ => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_of_nonneg (hg_nn z)).trans_le (hg_le z)) 2)
      fun z hz => by simp [hg_supp z fun h => hz (Metric.ball_subset_closedBall h)]),
    fun _ ht => heatEnergy_le_polarize hu c ht
      (hg_lip.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R0) fun z hz =>
          Metric.ball_subset_closedBall (not_imp_comm.mp (hg_supp z) hz))), hgt⟩

/-- Competitor class of bounded Lipschitz boundary-vanishing maps on `Metric.closedBall 0 R₀`
matching the `L²` norm, superlevel volumes, and heat energies of `f`. -/
private noncomputable def polarizeClass {n : ℕ} (R R0 M : ℝ) (L : ℝ≥0)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    Set C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0, ℝ) :=
  let B := {g : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0, ℝ) | (∀ x, g x ∈ Set.Icc 0 M)
    ∧ (∀ x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0,
      ‖(x : EuclideanSpace ℝ (Fin n))‖ = R0 → g x = 0) ∧ LipschitzWith L g}
  (B ∩ {g | ∀ s : ℝ, 0 < s → volume {x : EuclideanSpace ℝ (Fin n) | s < extendZeroBall R0 g x} ≤
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)}) ∩
  (B ∩ {g | ∫ x : EuclideanSpace ℝ (Fin n), (extendZeroBall R0 g x) ^ 2 = ∫ x, (f x) ^ 2}) ∩
  ⋂ k : ℕ, B ∩ {g | heatEnergy (1 / ((k : ℝ) + 1)) f ≤
    heatEnergy (1 / ((k : ℝ) + 1)) (extendZeroBall R0 g)}

/-- Compactness of `polarizeClass R R₀ M L f`. -/
private theorem isCompact_polarizeClass {n : ℕ} (R R0 M : ℝ) (L : ℝ≥0) (hM : 0 ≤ M)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : IsCompact (polarizeClass R R0 M L f) := by
  let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0
  have hB_cpt : IsCompact {g : C(K, ℝ) | (∀ x, g x ∈ Set.Icc 0 M) ∧ (∀ x : K,
      ‖(x : EuclideanSpace ℝ (Fin n))‖ = R0 → g x = 0) ∧ LipschitzWith L g} :=
    isCompact_closedBall_Icc_lipschitz R0 M L
  have hB_sub : {g : C(K, ℝ) | (∀ x, g x ∈ Set.Icc 0 M) ∧ (∀ x : K,
        ‖(x : EuclideanSpace ℝ (Fin n))‖ = R0 → g x = 0) ∧ LipschitzWith L g} ⊆
      {g : C(K, ℝ) | (∀ x, g x ∈ Set.Icc 0 M) ∧ ∀ x : K,
        ‖(x : EuclideanSpace ℝ (Fin n))‖ = R0 → g x = 0} := fun _ h => ⟨h.1, h.2.1⟩
  exact hB_cpt.of_isClosed_subset (((hB_cpt.isClosed.inter (isClosed_superlevel_volume_le R
    R0)).inter (((continuous_integral_sq_extendZeroBall (n := n) hM).mono
      (hB_sub.trans fun _ h => h.1)).preimage_isClosed_of_isClosed hB_cpt.isClosed
      isClosed_singleton)).inter
    (isClosed_iInter fun k => ((continuousOn_heatEnergy_extendZeroBall (n := n)
      (t := 1 / ((k : ℝ) + 1)) (by positivity) hM).mono hB_sub).preimage_isClosed_of_isClosed
        hB_cpt.isClosed isClosed_Ici)) fun _ hg => hg.1.1.1

/-- Nonnegative `f ∈ C_c^∞` supported in volume at most `volume (Metric.ball 0 R)` has a
continuous nonnegative competitor `g` on `Metric.closedBall 0 R` with equal `L²` norm and larger
heat energy at all times `1 / (k + 1)`. -/
private theorem exists_radial_heat_maximizer {n : ℕ} {R : ℝ} (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_cs : HasCompactSupport f) (hf_nn : ∀ x, 0 ≤ f x)
    (hvol : volume (Function.support f) ≤ volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ, Continuous g ∧ (∀ x, 0 ≤ g x) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), R ≤ ‖x‖ → g x = 0) ∧ (∫ x : EuclideanSpace ℝ (Fin n),
        (g x) ^ 2 = ∫ x : EuclideanSpace ℝ (Fin n), (f x) ^ 2) ∧
      (∀ k : ℕ, heatEnergy (1 / ((k : ℝ) + 1)) f ≤ heatEnergy (1 / ((k : ℝ) + 1)) g) := by
  obtain ⟨R1, hR1⟩ := hf_cs.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  let R0 : ℝ := max (R + 1) R1
  obtain ⟨M0, hM0⟩ := hf_cs.exists_bound_of_continuous hf_cd.continuous
  let M : ℝ := max M0 0
  have hM : 0 ≤ M := le_max_right _ _
  obtain ⟨L0, hL0⟩ := (hf_cs.fderiv ℝ).exists_bound_of_continuous
    ((hf_cd.of_le (by simp)).continuous_fderiv one_ne_zero)
  let L : ℝ≥0 := ⟨max L0 0, le_max_right _ _⟩
  let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R0
  have hmk : ∀ {h : EuclideanSpace ℝ (Fin n) → ℝ}, Continuous h → (∀ z, h z ∈ Set.Icc 0 M) →
      LipschitzWith L h → (∀ z ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R0, h z = 0) →
      (∀ s, 0 < s → volume {x : EuclideanSpace ℝ (Fin n) | s < h x} ≤
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)) → (∫ x, (h x) ^ 2 = ∫ x, (f x) ^ 2)
      → (∀ k : ℕ, heatEnergy (1 / ((k : ℝ) + 1)) f ≤ heatEnergy (1 / ((k : ℝ) + 1)) h) →
      ∃ kK : C(K, ℝ), extendZeroBall R0 kK = h ∧ kK ∈ polarizeClass R R0 M L f :=
    fun {h} hc hI hL hs hv hl hh => by
      let kK : C(K, ℝ) := ⟨fun z => h z, hc.comp continuous_subtypeVal⟩
      have hext : extendZeroBall R0 kK = h := extendZeroBall_mk_eq hc hs
      have hB : (∀ z, kK z ∈ Set.Icc 0 M) ∧
          (∀ z : K, ‖(z : EuclideanSpace ℝ (Fin n))‖ = R0 → kK z = 0) ∧ LipschitzWith L kK :=
        ⟨fun z => hI z, fun z hz => hs z (by simp [Metric.mem_ball, hz]),
          mul_one L ▸ hL.comp (LipschitzWith.subtypeVal K)⟩
      exact ⟨kK, hext, ⟨⟨⟨hB, fun s hsp => by simpa [hext] using hv s hsp⟩,
        ⟨hB, by simpa [hext] using hl⟩⟩, Set.mem_iInter.mpr fun k =>
          ⟨hB, by simpa [hext] using hh k⟩⟩⟩
  obtain ⟨fK, _, hfK_mem⟩ := hmk hf_cd.continuous (fun x => ⟨hf_nn x, (Real.norm_of_nonneg
      (hf_nn x) ▸ hM0 x).trans (le_max_left _ _)⟩) (lipschitzWith_of_nnNorm_fderiv_le
      (hf_cd.differentiable (by simp)) fun x => (hL0 x).trans (le_max_left _ _))
    (fun x hx => Classical.byContradiction fun hne => hx (Metric.ball_subset_ball (le_max_right _ _)
      (hR1 (subset_tsupport f hne)))) (fun s hs => (measure_mono fun x hx =>
      (lt_trans hs hx).ne').trans hvol) rfl fun _ => le_rfl
  obtain ⟨gK, hgK_mem, hgK_max⟩ := (isCompact_polarizeClass R R0 M L hM f).exists_isMaxOn
    ⟨fK, hfK_mem⟩ (continuous_gaussianMoment_extendZeroBall R0).continuousOn
  let g := extendZeroBall R0 gK
  have hgB := hgK_mem.1.1.1
  have hg_lip := extendZeroBall_lipschitzWith hgB.2.2 hgB.2.1
  have hg_nn := extendZeroBall_nonneg fun x => (hgB.1 x).1
  have hradial : ∀ x y : EuclideanSpace ℝ (Fin n), ‖x‖ < ‖y‖ → g y ≤ g x := fun x y hxy => by
    by_contra hlt
    obtain ⟨pg, hpg_Icc, hpg_lip, hpg_supp, hpg_vol, hpg_l2, hpg_heat, hgt⟩ :=
      exists_polarize_heatEnergy_le_gaussian_lt hg_lip hg_nn (fun w => (le_abs_self _).trans
          (Real.norm_eq_abs _ ▸ extendZeroBall_bdd_of_mem_Icc hM hgB.1 w))
        (fun _ => extendZeroBall_eq_zero_of_notMem_ball hgB.2.1) (fun s hs => hgK_mem.1.1.2 s hs)
        hxy (not_le.mp hlt)
    obtain ⟨pgK, hpgK_ext, hpgK_mem⟩ := hmk hpg_lip.continuous hpg_Icc hpg_lip hpg_supp hpg_vol
      (hpg_l2.trans hgK_mem.1.2.2) fun k => (Set.mem_iInter.mp hgK_mem.2 k).2.trans
        (hpg_heat _ (by positivity))
    exact absurd (hgK_max hpgK_mem) (not_le.mpr (by simpa [g, hpgK_ext] using hgt))
  exact ⟨g, hg_lip.continuous, hg_nn, fun x hx => by
    simpa [g] using eq_zero_of_radially_antitone_of_volume_le hR hg_lip.continuous hg_nn
      hradial (fun s hs => hgK_mem.1.1.2 s hs) hx,
    by simpa [g] using hgK_mem.1.2.2, fun k => by simpa [g] using (Set.mem_iInter.mp hgK_mem.2 k).2⟩

end PolarizeMaximizer

/-! ## Section 2: Fourier Heat-Kernel Identity, Plancherel, and Gradient Bound -/

section FourierHeat

private lemma integrable_rexp_neg_mul_sq_norm {n : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : EuclideanSpace ℝ (Fin n) => Real.exp (-b * ‖v‖ ^ 2)) :=
  ((GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin n)) (b := (b : ℂ)) (by simpa using hb) 0 0).norm).congr
    (Filter.Eventually.of_forall fun v => by
      dsimp only
      rw [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
        ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le])

private lemma integral_heatKernel {n : ℕ} {t : ℝ} (ht : 0 < t) :
    ∫ z : EuclideanSpace ℝ (Fin n), heatKernel t z = 1 := by
  have h1 : (fun z : EuclideanSpace ℝ (Fin n) => heatKernel t z) = fun z =>
      (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * Real.exp (-(4 * t)⁻¹ * ‖z‖ ^ 2) := funext fun z => by
    simp only [heatKernel]
    congr 2
    ring
  rw [h1, integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity),
    finrank_euclideanSpace, Fintype.card_fin, div_inv_eq_mul,
    show Real.pi * (4 * t) = 4 * Real.pi * t by ring,
    ← Real.rpow_add (by positivity [Real.pi_pos] : 0 < 4 * Real.pi * t),
    show (-(n : ℝ) / 2) + (n : ℝ) / 2 = 0 by ring, Real.rpow_zero]

/-- Fourier representation of the Euclidean Gaussian heat kernel. -/
private theorem heatKernel_eq_fourier_gaussian {n : ℕ} {t : ℝ} (ht : 0 < t)
    (z : EuclideanSpace ℝ (Fin n)) : ((heatKernel t z : ℝ) : ℂ) =
      ∫ ξ : EuclideanSpace ℝ (Fin n), (Real.fourierChar (⟪z, ξ⟫) : ℂ) *
        Complex.exp (-((4 * Real.pi ^ 2 * t : ℝ) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
  let b : ℝ := 4 * Real.pi ^ 2 * t
  have hb : 0 < b := by positivity [Real.pi_pos]
  have hfg := fourier_gaussian_innerProductSpace (V := EuclideanSpace ℝ (Fin n)) (b := (b : ℂ))
    (by simpa using hb) (-z)
  rw [Real.fourier_eq] at hfg
  have hlhs : (∫ ξ : EuclideanSpace ℝ (Fin n), (Real.fourierChar (-⟪ξ, -z⟫) : ℂ) •
      Complex.exp (-(b : ℂ) * ((‖ξ‖ : ℂ) ^ 2))) = ∫ ξ : EuclideanSpace ℝ (Fin n),
      (Real.fourierChar (⟪z, ξ⟫) : ℂ) * Complex.exp (-(b : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
      simp [inner_neg_right, real_inner_comm])
  have hbase : 0 < 4 * Real.pi * t := by positivity [Real.pi_pos]
  have hrhs : ((Real.pi : ℂ) / (b : ℂ)) ^ ((Module.finrank ℝ
      (EuclideanSpace ℝ (Fin n)) : ℂ) / 2) * Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖-z‖ : ℂ) ^ 2 /
      (b : ℂ)) = ((heatKernel t z : ℝ) : ℂ) := by
    rw [finrank_euclideanSpace, Fintype.card_fin, norm_neg,
      show (Real.pi : ℂ) / (b : ℂ) = (((4 * Real.pi * t)⁻¹ : ℝ) : ℂ) by
        dsimp only [b]; push_cast; field_simp [Real.pi_ne_zero, ht.ne'],
      show (((4 * Real.pi * t)⁻¹ : ℝ) : ℂ) ^ ((n : ℂ) / 2) =
          (((4 * Real.pi * t) ^ (-(n : ℝ) / 2) : ℝ) : ℂ) by
        rw [show (n : ℂ) / 2 = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cpow (inv_pos.mpr hbase).le, Real.inv_rpow hbase.le,
          ← Real.rpow_neg hbase.le, neg_div],
      show Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖z‖ : ℂ) ^ 2 / (b : ℂ)) =
          ((Real.exp (-‖z‖ ^ 2 / (4 * t)) : ℝ) : ℂ) by
        rw [Complex.ofReal_exp]; congr 1; dsimp only [b]; push_cast
        field_simp [Real.pi_ne_zero, ht.ne'],
      heatKernel]
    push_cast
    rfl
  exact hrhs.symm.trans (hfg.symm.trans hlhs)

private lemma fourierChar_conj_eq {r : ℝ} :
    star (Real.fourierChar r : ℂ) = (Real.fourierChar (-r) : ℂ) := by
  rw [Real.fourierChar_apply, Real.fourierChar_apply, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- Fourier representation of the Gaussian heat energy `heatEnergy t g`. -/
private theorem heatEnergy_eq_fourier_integral {n : ℕ} {t : ℝ} (ht : 0 < t)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Integrable g) :
    heatEnergy t g = ∫ ξ : EuclideanSpace ℝ (Fin n), ‖𝓕 (fun x => (g x : ℂ)) ξ‖ ^ 2 *
      Real.exp (-(4 * Real.pi ^ 2 * t) * ‖ξ‖ ^ 2) := by
  let b : ℝ := 4 * Real.pi ^ 2 * t
  have hb : 0 < b := by positivity [Real.pi_pos]
  let F : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) → ℂ :=
    fun q => (g q.fst.fst : ℂ) * ((Real.fourierChar (⟪q.fst.fst - q.fst.snd, q.snd⟫) : ℂ) *
      Complex.exp (-(b : ℂ) * ((‖q.snd‖ ^ 2 : ℝ) : ℂ))) * (g q.fst.snd : ℂ)
  have hR := Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable
  have hF_int : Integrable F ((volume.prod volume).prod volume) :=
    ((hg.norm.mul_prod hg.norm).mul_prod (integrable_rexp_neg_mul_sq_norm hb)).mono'
      ((hR.comp_fst.comp_fst.mul (by fun_prop : Continuous fun q : (EuclideanSpace ℝ (Fin n) ×
          EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) => (Real.fourierChar
          (⟪q.fst.fst - q.fst.snd, q.snd⟫) : ℂ) * Complex.exp (-(b : ℂ) *
            ((‖q.snd‖ ^ 2 : ℝ) : ℂ))).aestronglyMeasurable).mul hR.comp_snd.comp_fst)
      (Filter.Eventually.of_forall fun q => by
        simp only [F, norm_mul, Complex.norm_real, Circle.norm_coe, one_mul, ← Complex.ofReal_neg,
          ← Complex.ofReal_mul, ← Complex.ofReal_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact le_of_eq (by ring))
  apply Complex.ofReal_injective
  rw [heatEnergy_eq_integral_prod ht hg]
  refine (integral_ofReal (𝕜 := ℂ) (f := fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
      => g p.fst * heatKernel t (p.fst - p.snd) * g p.snd)).symm.trans (((integral_congr_ae
    (Filter.Eventually.of_forall fun p => by
      change ((g p.fst * heatKernel t (p.fst - p.snd) * g p.snd : ℝ) : ℂ) = _
      rw [Complex.ofReal_mul, Complex.ofReal_mul, heatKernel_eq_fourier_gaussian ht
        (p.fst - p.snd), ← integral_const_mul, ← integral_mul_const])).trans
    ((integral_integral_swap (f := fun p ξ => F (p, ξ)) hF_int).trans (integral_congr_ae
      (Filter.Eventually.of_forall fun ξ => ?_)))).trans (integral_ofReal (𝕜 := ℂ) (f := fun ξ :
    EuclideanSpace ℝ (Fin n) => ‖𝓕 (fun x => (g x : ℂ)) ξ‖ ^ 2 * Real.exp (-b * ‖ξ‖ ^ 2))))
  dsimp only
  let a1 (x : EuclideanSpace ℝ (Fin n)) : ℂ := (g x : ℂ) * (Real.fourierChar (⟪x, ξ⟫) : ℂ)
  let a2 (y : EuclideanSpace ℝ (Fin n)) : ℂ := (g y : ℂ) * (Real.fourierChar (-⟪y, ξ⟫) : ℂ)
  have ha2 : ∫ y, a2 y = 𝓕 (fun x => (g x : ℂ)) ξ := by
    rw [Real.fourier_eq]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
      simp [a2, Circle.smul_def, mul_comm])
  have ha1 : ∫ x, a1 x = star (𝓕 (fun x => (g x : ℂ)) ξ) := by
    rw [← ha2, Complex.star_def, ← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hcc : starRingEnd ℂ (Real.fourierChar (-⟪x, ξ⟫) : ℂ) = (Real.fourierChar ⟪x, ξ⟫ : ℂ) := by
      rw [← Complex.star_def, fourierChar_conj_eq, neg_neg]
    simp [a1, a2, hcc]
  rw [show (∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n), F (p, ξ) ∂volume.prod
      volume) = ∫ p, Complex.exp (-(b : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) * (a1 p.fst * a2 p.snd)
      ∂volume.prod volume from integral_congr_ae (Filter.Eventually.of_forall fun ⟨x, y⟩ => by
        dsimp only [F, a1, a2]
        rw [inner_sub_left, sub_eq_add_neg, AddChar.map_add_eq_mul, Circle.coe_mul]
        ring), integral_const_mul, integral_prod_mul, ha1, ha2, Complex.star_def, Complex.conj_mul',
    mul_comm]
  change ((‖𝓕 (fun x => (g x : ℂ)) ξ‖ : ℂ) ^ 2) * Complex.exp (-(b : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ))
    = ((‖𝓕 (fun x => (g x : ℂ)) ξ‖ ^ 2 * Real.exp (-b * ‖ξ‖ ^ 2) : ℝ) : ℂ)
  rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul]

private lemma norm_conv_le_of_nonneg {n : ℕ} {K h : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ}
    (hK_int : Integrable K) (hK_nn : ∀ y, 0 ≤ K y) (hK_one : ∫ y, K y = 1)
    (hh_bdd : ∀ y, ‖h y‖ ≤ M) : ‖∫ y : EuclideanSpace ℝ (Fin n), K y * h y‖ ≤ M :=
  (norm_integral_le_of_norm_le (hK_int.const_mul M) (Filter.Eventually.of_forall fun y => by
    rw [norm_mul, Real.norm_of_nonneg (hK_nn y), mul_comm]
    exact mul_le_mul_of_nonneg_right (hh_bdd y) (hK_nn y))).trans_eq
      (by rw [integral_const_mul, hK_one, mul_one])

private lemma heatKernel_comp_smul_sqrt {n : ℕ} {t : ℝ} (ht : 0 < t)
    (w : EuclideanSpace ℝ (Fin n)) :
    heatKernel t (Real.sqrt (4 * t) • w) = ((Real.sqrt (4 * t)) ^ n)⁻¹ * heatKernel (1 / 4) w := by
  have hsq : -‖Real.sqrt (4 * t) • w‖ ^ 2 / (4 * t) = -‖w‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [ht.ne']
  have hpow : ((Real.sqrt (4 * t)) ^ n)⁻¹ * (4 * Real.pi * (1 / 4 : ℝ)) ^ (-(n : ℝ) / 2) =
      (4 * Real.pi * t) ^ (-(n : ℝ) / 2) := by
    rw [show (4 * Real.pi * (1 / 4 : ℝ)) = Real.pi by ring, ← Real.rpow_natCast (Real.sqrt _) n,
      Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity),
      show -(1 / 2 * (n : ℝ)) = -(n : ℝ) / 2 by ring,
      ← Real.mul_rpow (by positivity) Real.pi_pos.le,
      show (4 * t) * Real.pi = 4 * Real.pi * t by ring]
  simp only [heatKernel, show (4 : ℝ) * (1 / 4) = 1 by ring, div_one, hsq]
  rw [← mul_assoc, hpow]

/-- Heat energy `heatEnergy t g` converges to `∫ (g x) ^ 2` as `t → 0+`. -/
private theorem heatEnergy_tendsto_l2 {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cont : Continuous g) (hg_cs : HasCompactSupport g) :
    Filter.Tendsto (fun t : ℝ => heatEnergy t g) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ x : EuclideanSpace ℝ (Fin n), (g x) ^ 2)) := by
  have hg_int : Integrable g := hg_cont.integrable_of_hasCompactSupport hg_cs
  obtain ⟨M, hM⟩ := hg_cs.exists_bound_of_continuous hg_cont
  have hk_int : Integrable (fun w : EuclideanSpace ℝ (Fin n) => heatKernel (1 / 4) w) := (show
    (fun w : EuclideanSpace ℝ (Fin n) => heatKernel (1 / 4) w) = fun w =>
      Real.pi ^ (-(n : ℝ) / 2) * Real.exp (-1 * ‖w‖ ^ 2) from funext fun w => by
        rw [heatKernel, show (4 : ℝ) * Real.pi * (1 / 4) = Real.pi by ring,
          show (4 : ℝ) * (1 / 4) = 1 by ring, div_one, neg_one_mul]) ▸
    (integrable_rexp_neg_mul_sq_norm zero_lt_one).const_mul _
  let G (t : ℝ) (x w : EuclideanSpace ℝ (Fin n)) :=
    heatKernel (1 / 4) w * g (x - Real.sqrt (4 * t) • w)
  have hG_m t x : AEStronglyMeasurable (G t x) := ((heatKernel_continuous (1 / 4)).mul
    (hg_cont.comp (continuous_const.sub (continuous_const_smul _)))).aestronglyMeasurable
  have hG_b t x w : ‖G t x w‖ ≤ M * heatKernel (1 / 4) w :=
    (norm_mul _ _).trans_le ((mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)).trans_eq
      (by rw [Real.norm_of_nonneg (heatKernel_nonneg (by positivity) w), mul_comm]))
  have hmain : Filter.Tendsto (fun t : ℝ => ∫ x, g x * ∫ w, G t x w) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ x : EuclideanSpace ℝ (Fin n), (g x) ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => M * ‖g x‖)
      (Filter.Eventually.of_forall fun t => (hg_cont.mul (continuous_of_dominated (hG_m t)
        (fun x => Filter.Eventually.of_forall (hG_b t x)) (hk_int.const_mul M)
        (Filter.Eventually.of_forall fun w => continuous_const.mul (hg_cont.comp
          (continuous_id.sub continuous_const))))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => Filter.Eventually.of_forall fun x => by
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (norm_conv_le_of_nonneg hk_int (fun y =>
          heatKernel_nonneg (t := 1 / 4) (by norm_num) y) (integral_heatKernel (by positivity))
          fun w => hM _) (norm_nonneg _)) (hg_int.norm.const_mul M)
      (Filter.Eventually.of_forall fun x => by
        have hlim := tendsto_integral_filter_of_dominated_convergence
          (fun w => M * heatKernel (1 / 4) w) (Filter.Eventually.of_forall fun t => hG_m t x)
          (Filter.Eventually.of_forall fun t => Filter.Eventually.of_forall (hG_b t x))
          (hk_int.const_mul M) (Filter.Eventually.of_forall fun w => by
            simpa [G, Real.sqrt_zero, zero_smul, sub_zero] using ((by fun_prop : Continuous
              fun t : ℝ => G t x w).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
        rw [integral_mul_const, integral_heatKernel (n := n) (by norm_num), one_mul] at hlim
        simpa [pow_two] using hlim.const_mul (g x))
  refine hmain.congr' (eventually_nhdsWithin_of_forall fun t ht => (integral_congr_ae
    (Filter.Eventually.of_forall fun x => ?_)).symm)
  simp_rw [mul_assoc, integral_const_mul]
  congr 1
  have hs_pos : 0 < Real.sqrt (4 * t) := Real.sqrt_pos.mpr (mul_pos (by norm_num) ht)
  have hsc := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := volume) (fun z :
    EuclideanSpace ℝ (Fin n) => heatKernel t z * g (x - z)) (Real.sqrt (4 * t)) (hR := hs_pos.le)
  rw [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul, ← integral_sub_left_eq_self
    (fun z : EuclideanSpace ℝ (Fin n) => heatKernel t z * g (x - z)) volume x] at hsc
  exact mul_left_cancel₀ (inv_ne_zero (pow_ne_zero n hs_pos.ne')) (by
    rw [show ((Real.sqrt (4 * t)) ^ n)⁻¹ * ∫ w, G t x w =
        ∫ w, heatKernel t (Real.sqrt (4 * t) • w) * g (x - Real.sqrt (4 * t) • w) from by
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun w => by
        dsimp only [G]
        rw [← mul_assoc, ← heatKernel_comp_smul_sqrt ht w])]
    simpa [sub_sub_cancel] using hsc.symm)

private lemma continuous_fourier_of_integrable {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : Integrable g) : Continuous (𝓕 g) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg

/-- Plancherel identity for compactly supported continuous real functions on
`EuclideanSpace ℝ (Fin n)`. -/
private theorem plancherel_of_continuous_hasCompactSupport {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cont : Continuous g) (hg_cs : HasCompactSupport g) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) => ‖𝓕 (fun x => (g x : ℂ)) ξ‖ ^ 2) ∧
      ∫ ξ : EuclideanSpace ℝ (Fin n), ‖𝓕 (fun x => (g x : ℂ)) ξ‖ ^ 2 =
        ∫ x : EuclideanSpace ℝ (Fin n), (g x) ^ 2 := by
  have hg_int : Integrable g := hg_cont.integrable_of_hasCompactSupport hg_cs
  let F (ξ : EuclideanSpace ℝ (Fin n)) : ℝ := ‖𝓕 (fun x => (g x : ℂ)) ξ‖ ^ 2
  have hF_cont : Continuous F := (continuous_fourier_of_integrable hg_int.ofReal).norm.pow 2
  let t (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let fk (k : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
    F ξ * Real.exp (-(4 * Real.pi ^ 2 * t k) * ‖ξ‖ ^ 2)
  have hmono : Monotone fun k ξ => ENNReal.ofReal (fk k ξ) := fun i j hij ξ =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      have ht_le : t j ≤ t i :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
      nlinarith [show 0 ≤ 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 by positivity])) (sq_nonneg _))
  have hsup (ξ : EuclideanSpace ℝ (Fin n)) :
      (⨆ k, ENNReal.ofReal (fk k ξ)) = ENNReal.ofReal (F ξ) := by
    have hfc : Continuous fun s : ℝ => F ξ * Real.exp (-(4 * Real.pi ^ 2 * s) * ‖ξ‖ ^ 2) := by
      fun_prop
    have h0 : Filter.Tendsto (fun s : ℝ => F ξ * Real.exp (-(4 * Real.pi ^ 2 * s) * ‖ξ‖ ^ 2))
        (nhds 0) (nhds (F ξ)) := by
      simpa using hfc.tendsto 0
    exact tendsto_nhds_unique (tendsto_atTop_iSup fun i j hij => hmono hij ξ)
      ((ENNReal.continuous_ofReal.tendsto (F ξ)).comp
        (h0.comp tendsto_one_div_add_atTop_nhds_zero_nat))
  have hlint_fk (k : ℕ) : ∫⁻ ξ, ENNReal.ofReal (fk k ξ) = ENNReal.ofReal (heatEnergy (t k) g) := by
    have hfk_int : Integrable (fk k) :=
      ((integrable_rexp_neg_mul_sq_norm (n := n) (b := 4 * Real.pi ^ 2 * t k)
        (by positivity [Real.pi_pos])).const_mul ((∫ x, ‖g x‖) ^ 2)).mono'
        (hF_cont.mul (by fun_prop)).aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (by
            simpa only [Complex.norm_real] using
              Real.norm_fourier_le_integral_norm (fun x => (g x : ℂ)) ξ) 2) (Real.exp_pos _).le)
    rw [← ofReal_integral_eq_lintegral_ofReal hfk_int
      (Filter.Eventually.of_forall fun ξ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le),
      heatEnergy_eq_fourier_integral (by positivity : 0 < t k) hg_int]
  have hlint_eq : ∫⁻ ξ, ENNReal.ofReal (F ξ) = ENNReal.ofReal (∫ x, (g x) ^ 2) := calc
    ∫⁻ ξ, ENNReal.ofReal (F ξ) = ∫⁻ ξ, ⨆ k, ENNReal.ofReal (fk k ξ) :=
      lintegral_congr fun ξ => (hsup ξ).symm
    _ = ⨆ k, ∫⁻ ξ, ENNReal.ofReal (fk k ξ) := lintegral_iSup
        (fun k => (ENNReal.continuous_ofReal.comp (hF_cont.mul (by fun_prop))).measurable) hmono
    _ = ⨆ k, ENNReal.ofReal (heatEnergy (t k) g) := by simp_rw [hlint_fk]
    _ = ENNReal.ofReal (∫ x, (g x) ^ 2) := tendsto_nhds_unique (tendsto_atTop_iSup fun i j hij =>
        (hlint_fk i).symm ▸ (hlint_fk j).symm ▸ lintegral_mono (hmono hij))
        ((ENNReal.continuous_ofReal.tendsto _).comp ((heatEnergy_tendsto_l2 hg_cont hg_cs).comp
          (tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
            Filter.Eventually.of_forall fun _ => Set.mem_Ioi.mpr (by positivity)⟩)))
  have hF_int : Integrable F := ⟨hF_cont.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _)).mpr
      (hlint_eq ▸ ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hF_int (Filter.Eventually.of_forall fun _ =>
    sq_nonneg _)] at hlint_eq
  exact ⟨hF_int, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)).mp hlint_eq⟩

/-- Gradient `L²` energy identity `∫ ‖∇u‖² = ∫ 4π² ‖ξ‖² ‖𝓕 u(ξ)‖²` for `u ∈ C_c^∞`. -/
private theorem grad_l2_eq_fourier_of_contDiff {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cd : ContDiff ℝ (⊤ : ℕ∞) u) (hu_cs : HasCompactSupport u) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) =>
        4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 (fun x => (u x : ℂ)) ξ‖ ^ 2) ∧
      ∫ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ u x‖ ^ 2 =
        ∫ ξ : EuclideanSpace ℝ (Fin n),
          4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 (fun x => (u x : ℂ)) ξ‖ ^ 2 := by
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i => EuclideanSpace.single i 1
  let uS : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    (hu_cs.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hu_cd)
  let du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i x => fderiv ℝ u x (e i)
  have hdu_cont (i : Fin n) : Continuous (du i) :=
    ((hu_cd.of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdu_cs (i : Fin n) : HasCompactSupport (du i) :=
    (hu_cs.fderiv ℝ).comp_left (g := fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => T (e i)) rfl
  have hdu_four (i : Fin n) (ξ : EuclideanSpace ℝ (Fin n)) : ‖𝓕 (fun x => (du i x : ℂ)) ξ‖ ^ 2 =
      4 * Real.pi ^ 2 * ⟪ξ, e i⟫ ^ 2 * ‖𝓕 (fun x => (u x : ℂ)) ξ‖ ^ 2 := by
    let dfS : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := LineDeriv.lineDerivOp (e i) uS
    have hdf_eq : (dfS : EuclideanSpace ℝ (Fin n) → ℂ) = fun x => (du i x : ℂ) := funext fun x => by
      dsimp only [dfS, du]
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      change fderiv ℝ (Complex.ofRealCLM ∘ u) x (e i) = _
      rw [(Complex.ofRealCLM.hasFDerivAt.comp x
        ((hu_cd.differentiable (by simp)).differentiableAt (x := x)).hasFDerivAt).fderiv]
      rfl
    have hfd : 𝓕 dfS ξ = (2 * (Real.pi : ℂ) * Complex.I) * (⟪ξ, e i⟫ : ℂ) * 𝓕 uS ξ := by
      rw [SchwartzMap.fourier_lineDerivOp_eq, smul_apply, SchwartzMap.smulLeftCLM_apply_apply
        (show (inner ℝ · (e i) : EuclideanSpace ℝ (Fin n) → ℝ).HasTemperateGrowth from by
          fun_prop)]
      simp [Complex.real_smul, mul_assoc]
    rw [← hdf_eq, ← SchwartzMap.fourier_coe dfS, hfd, SchwartzMap.fourier_coe uS]
    change ‖(2 * (Real.pi : ℂ) * Complex.I) * (⟪ξ, e i⟫ : ℂ) * 𝓕 (fun x => (u x : ℂ)) ξ‖ ^ 2 = _
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, mul_one, mul_pow, sq_abs]
    ring
  have hsum_four : (fun ξ : EuclideanSpace ℝ (Fin n) => ∑ i : Fin n,
      ‖𝓕 (fun x => (du i x : ℂ)) ξ‖ ^ 2) = fun ξ =>
      4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 (fun x => (u x : ℂ)) ξ‖ ^ 2 := funext fun ξ => by
    simp_rw [hdu_four, ← Finset.sum_mul, ← Finset.mul_sum]
    congr 2
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by
      simp [e, EuclideanSpace.inner_single_right, Real.norm_eq_abs, sq_abs]
  have hpl := fun i => plancherel_of_continuous_hasCompactSupport (hdu_cont i) (hdu_cs i)
  refine ⟨hsum_four ▸ integrable_finsetSum _ fun i _ => (hpl i).1, ?_⟩
  have hgrad_pt : (fun x : EuclideanSpace ℝ (Fin n) => ‖fderiv ℝ u x‖ ^ 2) =
      fun x => ∑ i : Fin n, (du i x) ^ 2 := funext fun x => by
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i : Fin n => du i x)
    have hv_eq : fderiv ℝ u x = innerSL ℝ v := by
      ext w
      rw [innerSL_apply_apply ℝ v w, EuclideanSpace.inner_eq_star_dotProduct]
      conv_lhs => rw [show w = ∑ i : Fin n, w.ofLp i • e i from by
        ext j
        simp [e, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]]
      simp [du, v, dotProduct]
    rw [hv_eq, innerSL_apply_norm, PiLp.norm_sq_eq_of_L2]
    simp [v]
  have hdu2_int (i : Fin n) : Integrable (fun x : EuclideanSpace ℝ (Fin n) => (du i x) ^ 2) :=
    ((hdu_cont i).pow 2).integrable_of_hasCompactSupport
      ((hdu_cs i).comp_left (zero_pow two_ne_zero))
  rw [hgrad_pt, ← hsum_four, integral_finsetSum _ fun i _ => hdu2_int i,
    integral_finsetSum _ fun i _ => (hpl i).1]
  exact Finset.sum_congr rfl fun i _ => (hpl i).2.symm

private lemma one_sub_exp_div_le_of_le {a t1 t2 : ℝ} (ht1 : 0 < t1) (ht2 : 0 < t2)
    (h12 : t2 ≤ t1) : (1 - Real.exp (-a * t1)) / t1 ≤ (1 - Real.exp (-a * t2)) / t2 := by
  let θ : ℝ := t2 / t1
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-a * t1)) (sub_nonneg.mpr
    ((div_le_one ht1).mpr h12)) (show 0 ≤ θ by positivity) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  rw [show θ * (-a * t1) = -a * t2 by dsimp only [θ]; field_simp [ht1.ne']] at hconv
  rw [← show θ * (1 - Real.exp (-a * t1)) / t2 = (1 - Real.exp (-a * t1)) / t1 by
    dsimp only [θ]; field_simp [ht1.ne', ht2.ne']]
  exact div_le_div_of_nonneg_right (by linarith) ht2.le

private lemma heatEnergy_diff_quot_eq_fourier {n : ℕ} {t : ℝ} (ht : 0 < t)
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh_int : Integrable h)
    (hFh_int : Integrable (fun ξ => ‖𝓕 (fun x => (h x : ℂ)) ξ‖ ^ 2))
    (hFh_eq : ∫ ξ, ‖𝓕 (fun x => (h x : ℂ)) ξ‖ ^ 2 = ∫ x, (h x) ^ 2) :
    Integrable (fun ξ => ‖𝓕 (fun x => (h x : ℂ)) ξ‖ ^ 2 * ((1 - Real.exp (-(4 * Real.pi ^ 2 *
      ‖ξ‖ ^ 2) * t)) / t)) ∧ ∫ ξ, ‖𝓕 (fun x => (h x : ℂ)) ξ‖ ^ 2 * ((1 - Real.exp
      (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * t)) / t) = ((∫ x, (h x) ^ 2) - heatEnergy t h) / t := by
  let c : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ => 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2
  let Fh : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ => ‖𝓕 (fun x => (h x : ℂ)) ξ‖ ^ 2
  have he_int : Integrable (fun ξ => Fh ξ * Real.exp (-c ξ * t)) :=
    hFh_int.mono' (hFh_int.aestronglyMeasurable.mul (by fun_prop : Continuous fun ξ :
      EuclideanSpace ℝ (Fin n) => Real.exp (-c ξ * t)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
        exact mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) ht.le)))
  rw [show (fun ξ => Fh ξ * ((1 - Real.exp (-(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * t)) / t)) =
      fun ξ => t⁻¹ * (Fh ξ - Fh ξ * Real.exp (-c ξ * t)) by ext ξ; dsimp only [c]; ring]
  refine ⟨(hFh_int.sub he_int).const_mul _, ?_⟩
  have hhe' : heatEnergy t h = ∫ ξ, Fh ξ * Real.exp (-c ξ * t) := by
    rw [heatEnergy_eq_fourier_integral ht hh_int]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by simp only [Fh, c]; ring_nf)
  rw [integral_const_mul, integral_sub hFh_int he_int, hFh_eq, hhe', div_eq_inv_mul]

private lemma tendsto_one_sub_exp_div (c : ℝ) :
    Filter.Tendsto (fun k : ℕ => (1 - Real.exp (-c * (1 / ((k : ℝ) + 1)))) / (1 / ((k : ℝ) + 1)))
      Filter.atTop (nhds c) := by
  have hd : HasDerivAt (fun s : ℝ => Real.exp (-c * s)) (-c) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (-c)).exp)
  have h1 : Filter.Tendsto (fun s : ℝ => (1 - Real.exp (-c * s)) / s) (nhdsWithin 0 (Set.Ioi 0))
      (nhds c) := (neg_neg c ▸ hd.tendsto_slope_zero_right.neg).congr' (Filter.Eventually.of_forall
    fun s => by simp [div_eq_mul_inv]; ring)
  exact h1.comp (tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Filter.Eventually.of_forall fun k : ℕ => one_div_pos.mpr (by positivity)⟩)

/-- Heat-energy domination `heatEnergy t_k f ≤ heatEnergy t_k g` with equal `L²` norm yields
`4π² ∫ ‖ξ‖² ‖𝓕 g(ξ)‖² ≤ ∫ ‖∇f‖²`. -/
private theorem fourier_weighted_l2_le_grad_l2 {n : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f) (hf_cs : HasCompactSupport f)
    (hg_cont : Continuous g) (hg_cs : HasCompactSupport g)
    (hl2 : ∫ x : EuclideanSpace ℝ (Fin n), (g x) ^ 2 = ∫ x : EuclideanSpace ℝ (Fin n), (f x) ^ 2)
    (hheat : ∀ k : ℕ, heatEnergy (1 / ((k : ℝ) + 1)) f ≤ heatEnergy (1 / ((k : ℝ) + 1)) g) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) =>
        4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 (fun x => (g x : ℂ)) ξ‖ ^ 2) ∧
      ∫ ξ : EuclideanSpace ℝ (Fin n),
          4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 (fun x => (g x : ℂ)) ξ‖ ^ 2 ≤
        ∫ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ f x‖ ^ 2 := by
  let c (ξ : EuclideanSpace ℝ (Fin n)) : ℝ := 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2
  let Fg (ξ : EuclideanSpace ℝ (Fin n)) : ℝ := ‖𝓕 (fun x => (g x : ℂ)) ξ‖ ^ 2
  have hFg_cont : Continuous Fg := (continuous_fourier_of_integrable
    (hg_cont.integrable_of_hasCompactSupport hg_cs).ofReal).norm.pow 2
  have ⟨hFg_int, hFg_eq⟩ := plancherel_of_continuous_hasCompactSupport hg_cont hg_cs
  have ⟨hFf_int, hFf_eq⟩ := plancherel_of_continuous_hasCompactSupport hf_cd.continuous hf_cs
  have ⟨hcFf_int, hgrad_eq⟩ := grad_l2_eq_fourier_of_contDiff hf_cd hf_cs
  let t (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  let q (k : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ := (1 - Real.exp (-c ξ * t k)) / t k
  have hg_d (k : ℕ) := heatEnergy_diff_quot_eq_fourier (by positivity : 0 < t k)
    (hg_cont.integrable_of_hasCompactSupport hg_cs) hFg_int hFg_eq
  have hstep (k : ℕ) : ∫ ξ, Fg ξ * q k ξ ≤ ∫ x, ‖fderiv ℝ f x‖ ^ 2 := by
    have hf_d := heatEnergy_diff_quot_eq_fourier (by positivity : 0 < t k)
      (hf_cd.continuous.integrable_of_hasCompactSupport hf_cs) hFf_int hFf_eq
    rw [(hg_d k).2, hgrad_eq]
    calc ((∫ x, (g x) ^ 2) - heatEnergy (t k) g) / t k
        ≤ ((∫ x, (f x) ^ 2) - heatEnergy (t k) f) / t k :=
          div_le_div_of_nonneg_right (by linarith [hl2, hheat k]) (by positivity : 0 ≤ t k)
      _ = ∫ ξ, ‖𝓕 (fun x => (f x : ℂ)) ξ‖ ^ 2 * q k ξ := hf_d.2.symm
      _ ≤ ∫ ξ, c ξ * ‖𝓕 (fun x => (f x : ℂ)) ξ‖ ^ 2 := integral_mono hf_d.1 hcFf_int fun ξ => by
          rw [mul_comm (c ξ)]
          exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity : 0 < t k)).mpr
            (by linarith [Real.add_one_le_exp (-c ξ * t k)])) (sq_nonneg _)
  have hmono : Monotone fun k ξ => ENNReal.ofReal (Fg ξ * q k ξ) := fun i j hij ξ =>
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (one_sub_exp_div_le_of_le
      (by positivity : 0 < t i) (by positivity : 0 < t j) (one_div_le_one_div_of_le
        (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1))) (sq_nonneg _))
  have hsup (ξ : EuclideanSpace ℝ (Fin n)) :
      (⨆ k, ENNReal.ofReal (Fg ξ * q k ξ)) = ENNReal.ofReal (c ξ * Fg ξ) :=
    tendsto_nhds_unique (tendsto_atTop_iSup fun i j hij => hmono hij ξ)
      ((ENNReal.continuous_ofReal.tendsto _).comp
        (mul_comm (c ξ) (Fg ξ) ▸ (tendsto_one_sub_exp_div (c ξ)).const_mul (Fg ξ)))
  have hlint_le : ∫⁻ ξ, ENNReal.ofReal (c ξ * Fg ξ) ≤ ENNReal.ofReal (∫ x, ‖fderiv ℝ f x‖ ^ 2) :=
    calc ∫⁻ ξ, ENNReal.ofReal (c ξ * Fg ξ) = ∫⁻ ξ, ⨆ k, ENNReal.ofReal (Fg ξ * q k ξ) :=
      lintegral_congr fun ξ => (hsup ξ).symm
    _ = ⨆ k, ∫⁻ ξ, ENNReal.ofReal (Fg ξ * q k ξ) := lintegral_iSup
        (fun k => (ENNReal.continuous_ofReal.comp (hFg_cont.mul (by fun_prop))).measurable) hmono
    _ ≤ ENNReal.ofReal (∫ x, ‖fderiv ℝ f x‖ ^ 2) := iSup_le fun k =>
        (ofReal_integral_eq_lintegral_ofReal (hg_d k).1 (Filter.Eventually.of_forall fun ξ =>
          mul_nonneg (sq_nonneg _) (div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
              (by positivity : 0 ≤ t k)))) (by positivity : 0 ≤ t k)))).symm ▸
          ENNReal.ofReal_le_ofReal (hstep k)
  have hcFg_int : Integrable (fun ξ => c ξ * Fg ξ) := ⟨((by fun_prop : Continuous c).mul
    hFg_cont).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall
      fun _ => mul_nonneg (by positivity) (sq_nonneg _))).mpr
      (lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hcFg_int
    (Filter.Eventually.of_forall fun _ => mul_nonneg (by positivity) (sq_nonneg _))] at hlint_le
  exact ⟨hcFg_int, (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)).mp
    hlint_le⟩

end FourierHeat

/-! ## Section 3: Dilation, Mollification, and Faber–Krahn Inequality -/

section FaberKrahn

/-- First Dirichlet Laplacian eigenvalue `μ₁^Dir(K)` via the Rayleigh quotient infimum on
`C_c^∞(K)`. For `f : EuclideanSpace ℝ (Fin n) → ℝ`, `‖fderiv ℝ f x‖ ^ 2 = ∑_i (∂_i f(x)) ^ 2`. -/
@[expose] noncomputable def dirichletFirstEig {n : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sInf {q : ℝ | ∃ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
    tsupport f ⊆ K ∧ (0 < ∫ x, (f x) ^ 2) ∧ q = (∫ x, ‖fderiv ℝ f x‖ ^ 2) / (∫ x, (f x) ^ 2)}

private lemma fourier_comp_smul_pos {n : ℕ} {a : ℝ} (ha : 0 < a)
    (g : EuclideanSpace ℝ (Fin n) → ℂ) (ξ : EuclideanSpace ℝ (Fin n)) :
    𝓕 (fun x => g (a • x)) ξ = (((a ^ n)⁻¹ : ℝ) : ℂ) * 𝓕 g (a⁻¹ • ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have h1 := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := volume)
    (fun y : EuclideanSpace ℝ (Fin n) => Real.fourierChar (-⟪y, a⁻¹ • ξ⟫) • g y) a (hR := ha.le)
  rw [finrank_euclideanSpace, Fintype.card_fin, Complex.real_smul] at h1
  rw [← h1]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
    simp [real_inner_smul_left, real_inner_smul_right, inv_mul_cancel_left₀ ha.ne'])

/-- Mollifying a continuous function vanishing outside `Metric.ball 0 r` by a `ContDiffBump` of
outer radius `ρ` with `r + ρ < R` produces a `C_c^∞(Metric.ball 0 R)` function whose gradient `L²`
energy is at most the weighted Fourier `L²` energy of `h`. -/
private theorem mollify_contDiff_tsupport_grad_l2_le {n : ℕ} {R r ρ : ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh_cont : Continuous h)
    (hh_zero : ∀ x : EuclideanSpace ℝ (Fin n), r ≤ ‖x‖ → h x = 0)
    (hh_wint : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) =>
      4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 (fun x => (h x : ℂ)) ξ‖ ^ 2))
    (hrho : r + ρ < R) (b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) (hb_out : b.rOut = ρ) :
    let u := (b.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h
    ContDiff ℝ (⊤ : ℕ∞) u ∧ HasCompactSupport u ∧
      tsupport u ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R ∧
      ∫ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ u x‖ ^ 2 ≤ ∫ ξ : EuclideanSpace ℝ (Fin n),
        4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 (fun x => (h x : ℂ)) ξ‖ ^ 2 := by
  intro u
  have hh_cs : HasCompactSupport h := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 r) fun x hx => Classical.byContradiction fun hnot => by
      have hlt : r < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hnot
      exact hx (hh_zero x hlt.le)
  have hu_cd : ContDiff ℝ (⊤ : ℕ∞) u := b.hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (b.contDiff_normed (n := (⊤ : ℕ∞)))
    hh_cont.locallyIntegrable
  have hu_tsupp : tsupport u ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R := by
    refine (closure_minimal ((support_convolution_subset (f := b.normed volume) (g := h)
        (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)).trans ?_)
      (Metric.isClosed_closedBall (x := 0) (ε := ρ + r))).trans (Metric.closedBall_subset_ball
        (by linarith))
    rintro z ⟨y1, hy1, y2, hy2, rfl⟩
    rw [b.support_normed_eq, hb_out] at hy1
    have h1 : ‖y1‖ < ρ := by simpa [Metric.mem_ball] using hy1
    have h2 : ‖y2‖ < r := Classical.byContradiction fun hge => hy2 (hh_zero y2 (not_lt.mp hge))
    exact Metric.mem_closedBall.mpr ((dist_zero_right _).le.trans ((norm_add_le y1 y2).trans
      (by linarith)))
  have hu_cs : HasCompactSupport u := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 R) ((subset_tsupport _).trans (hu_tsupp.trans
      Metric.ball_subset_closedBall))
  refine ⟨hu_cd, hu_cs, hu_tsupp, ?_⟩
  have ⟨hu_wint, hu_weq⟩ := grad_l2_eq_fourier_of_contDiff hu_cd hu_cs
  rw [hu_weq]
  refine integral_mono hu_wint hh_wint fun ξ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  have huc : (fun x => (u x : ℂ)) = (fun y => (b.normed volume y : ℂ)) ⋆[ContinuousLinearMap.mul ℂ
      ℂ, volume] (fun y => (h y : ℂ)) := funext fun x => by
    simp only [u, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
      ContinuousLinearMap.mul_apply', ← Complex.ofReal_mul]
    exact (integral_ofReal (𝕜 := ℂ)).symm
  rw [(congr_arg (fun F : EuclideanSpace ℝ (Fin n) → ℂ => 𝓕 F ξ) huc).trans
    (Real.fourier_mul_convolution_eq (b.continuous_normed.integrable_of_hasCompactSupport
      b.hasCompactSupport_normed).ofReal (hh_cont.integrable_of_hasCompactSupport hh_cs).ofReal ξ),
    norm_mul, mul_pow]
  have hη_hat : ‖𝓕 (fun y : EuclideanSpace ℝ (Fin n) => (b.normed volume y : ℂ)) ξ‖ ≤ 1 :=
    (Real.norm_fourier_le_integral_norm _ _).trans_eq ((integral_congr_ae
      (Filter.Eventually.of_forall fun y => by
        rw [Complex.norm_real, Real.norm_of_nonneg (b.nonneg_normed y)])).trans b.integral_normed)
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hη_hat)

/-- `L²` convergence of `ContDiffBump` mollifications `((b m).normed volume) ⋆ h` to `h`. -/
private theorem mollify_sq_integral_tendsto {n : ℕ} {R : ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh_cont : Continuous h) (hh_cs : HasCompactSupport h)
    (b : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
    (hb_lim : Filter.Tendsto (fun m => (b m).rOut) Filter.atTop (nhds 0))
    (hb_supp : ∀ m x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R →
      ((b m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x = 0) :
    Filter.Tendsto (fun m => ∫ x : EuclideanSpace ℝ (Fin n),
        (((b m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x) ^ 2)
      Filter.atTop (nhds (∫ x : EuclideanSpace ℝ (Fin n), (h x) ^ 2)) := by
  obtain ⟨M, hM⟩ := hh_cs.exists_bound_of_continuous hh_cont
  refine tendsto_integral_of_dominated_convergence ((Metric.ball (0 : EuclideanSpace ℝ (Fin n))
      R).indicator fun _ => M ^ 2) (fun m => (((b m).hasCompactSupport_normed
      ).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ((b m).contDiff_normed (n := (⊤ : ℕ∞))) hh_cont.locallyIntegrable).continuous.pow 2
      |>.aestronglyMeasurable) ((integrable_indicator_iff (measurableSet_ball (x := (0 :
      EuclideanSpace ℝ (Fin n))) (ε := R))).mpr (integrableOn_const (hs := (measure_ball_lt_top
      (x := (0 : EuclideanSpace ℝ (Fin n))) (r := R)).ne))) (fun m => Filter.Eventually.of_forall
    fun x => by
      by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R
      · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (by
          simpa [Real.norm_eq_abs, convolution_def] using norm_conv_le_of_nonneg
            ((b m).continuous_normed.integrable_of_hasCompactSupport (b m).hasCompactSupport_normed)
            (b m).nonneg_normed (b m).integral_normed fun y => hM (x - y)) 2
      · rw [Set.indicator_of_notMem hx, hb_supp m x hx]
        simp) (Filter.Eventually.of_forall fun x =>
    (ContDiffBump.convolution_tendsto_right_of_continuous hb_lim hh_cont x).pow 2)

/-- Dilation scaling of the weighted Fourier `L²` energy for `0 < a`. -/
private theorem fourier_weighted_l2_comp_smul_le {n : ℕ} {a E : ℝ} (ha : 0 < a)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_wint : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) =>
      4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 (fun x => (g x : ℂ)) ξ‖ ^ 2))
    (hg_wle : ∫ ξ : EuclideanSpace ℝ (Fin n),
      4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 (fun x => (g x : ℂ)) ξ‖ ^ 2 ≤ E) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) => 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 *
      ‖𝓕 (fun x => (g (a • x) : ℂ)) ξ‖ ^ 2) ∧ ∫ ξ : EuclideanSpace ℝ (Fin n),
      4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 (fun x => (g (a • x) : ℂ)) ξ‖ ^ 2 ≤ a ^ 2 * (a ^ n)⁻¹ * E := by
  have hwfn : (fun ξ : EuclideanSpace ℝ (Fin n) => 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 *
      ‖𝓕 (fun x => (g (a • x) : ℂ)) ξ‖ ^ 2) = fun ξ => (a ^ 2 * ((a ^ n)⁻¹) ^ 2) *
      (4 * Real.pi ^ 2 * ‖a⁻¹ • ξ‖ ^ 2 * ‖𝓕 (fun x => (g x : ℂ)) (a⁻¹ • ξ)‖ ^ 2) :=
    funext fun ξ => by
      rw [fourier_comp_smul_pos ha (fun x => (g x : ℂ)) ξ, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg ha.le n)), mul_pow, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr ha.le), mul_pow]
      field_simp [ha.ne']
  refine ⟨hwfn ▸ (hg_wint.comp_smul (inv_ne_zero ha.ne')).const_mul _, ?_⟩
  rw [hwfn, integral_const_mul, MeasureTheory.Measure.integral_comp_inv_smul volume (fun ζ :
    EuclideanSpace ℝ (Fin n) => 4 * Real.pi ^ 2 * ‖ζ‖ ^ 2 * ‖𝓕 (fun x => (g x : ℂ)) ζ‖ ^ 2) a,
    finrank_euclideanSpace, Fintype.card_fin, abs_of_pos (pow_pos ha n), smul_eq_mul,
    ← mul_assoc, show a ^ 2 * ((a ^ n)⁻¹) ^ 2 * a ^ n = a ^ 2 * (a ^ n)⁻¹ by field_simp [ha.ne']]
  exact mul_le_mul_of_nonneg_left hg_wle (by positivity)

/-- Any `f ∈ C_c^∞(K)` with `0 < ∫ (f x) ^ 2` bounds `dirichletFirstEig K` from above. -/
theorem dirichletFirstEig_le_rayleigh {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f)
    (hf_cs : HasCompactSupport f) (hf_ts : tsupport f ⊆ K)
    (hf_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin n), (f x) ^ 2) :
    dirichletFirstEig K ≤
      (∫ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ f x‖ ^ 2) / ∫ x, (f x) ^ 2 :=
  csInf_le ⟨0, fun _ ⟨_, _, _, _, hp, hq⟩ =>
    hq ▸ div_nonneg (integral_nonneg fun _ => sq_nonneg _) hp.le⟩
    ⟨f, hf_cd, hf_cs, hf_ts, hf_pos, rfl⟩

/-- Fourier Sobolev-eigenvalue bound on `Metric.ball 0 R`: any continuous `g` vanishing for
`R ≤ ‖x‖` with `0 < ∫ (g x) ^ 2` and finite weighted Fourier energy satisfies
`dirichletFirstEig (Metric.ball 0 R) ≤ (∫ 4π² ‖ξ‖² ‖𝓕 g(ξ)‖²) / (∫ (g x) ^ 2)`. -/
private theorem dirichletFirstEig_ball_le_of_fourier_le {n : ℕ} {R E : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cont : Continuous g)
    (hg_zero : ∀ x : EuclideanSpace ℝ (Fin n), R ≤ ‖x‖ → g x = 0)
    (hg_l2_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin n), (g x) ^ 2)
    (hg_wint : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) =>
      4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 (fun x => (g x : ℂ)) ξ‖ ^ 2))
    (hg_wle : ∫ ξ : EuclideanSpace ℝ (Fin n),
        4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 (fun x => (g x : ℂ)) ξ‖ ^ 2 ≤ E) :
    dirichletFirstEig (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) ≤
      E / ∫ x : EuclideanSpace ℝ (Fin n), (g x) ^ 2 := by
  have hR : 0 < R := by
    by_contra hle
    have hg0 : g = 0 := funext fun x => hg_zero x ((not_lt.mp hle).trans (norm_nonneg x))
    simp [hg0] at hg_l2_pos
  have heps (eps : ℝ) (heps : 0 < eps) : dirichletFirstEig
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) ≤
      (1 + eps) ^ 2 * (E / ∫ x : EuclideanSpace ℝ (Fin n), (g x) ^ 2) := by
    let a : ℝ := 1 + eps
    have ha0 : 0 < a := by positivity
    let h (x : EuclideanSpace ℝ (Fin n)) : ℝ := g (a • x)
    have hh_zero (x : EuclideanSpace ℝ (Fin n)) (hx : R / a ≤ ‖x‖) : h x = 0 := hg_zero (a • x)
      ((norm_smul a x).symm ▸ (Real.norm_of_nonneg ha0.le).symm ▸ (div_le_iff₀' ha0).mp hx)
    have hh_cs : HasCompactSupport h := HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall 0 (R / a)) fun x hx => Classical.byContradiction fun hgt =>
        hx (hh_zero x (not_le.mp (by simpa [Metric.mem_closedBall, dist_zero_right] using hgt)).le)
    have hh_l2 : ∫ x, (h x) ^ 2 = (a ^ n)⁻¹ * ∫ x, (g x) ^ 2 := by
      simpa [h, finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] using
        MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := volume)
          (fun y : EuclideanSpace ℝ (Fin n) => (g y) ^ 2) a (hR := ha0.le)
    have hh_l2_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin n), (h x) ^ 2 :=
      hh_l2 ▸ mul_pos (inv_pos.mpr (pow_pos ha0 n)) hg_l2_pos
    obtain ⟨hh_wint, hh_wle⟩ := fourier_weighted_l2_comp_smul_le ha0 hg_wint hg_wle
    let gap : ℝ := R - R / a
    have hgap : 0 < gap := sub_pos.mpr (div_lt_self hR (by linarith))
    let b (m : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
      ⟨gap / ((m : ℝ) + 2) / 2, gap / ((m : ℝ) + 2), by positivity, half_lt_self (by positivity)⟩
    have hu_props (m : ℕ) := mollify_contDiff_tsupport_grad_l2_le
      (hg_cont.comp (continuous_const_smul a)) hh_zero hh_wint (show R / a + gap / ((m : ℝ) + 2)
        < R by dsimp only [gap]; linarith [div_lt_self hgap (by linarith : (1 : ℝ) < m + 2)])
      (b m) rfl
    have hu_l2_tend := mollify_sq_integral_tendsto (hg_cont.comp (continuous_const_smul a)) hh_cs b
      (by simpa [b, div_eq_mul_inv, add_assoc, one_add_one_eq_two] using
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (Filter.tendsto_add_atTop_nat 1)).const_mul gap) fun m x hx =>
      Classical.byContradiction fun hne => hx ((hu_props m).2.2.1 (subset_tsupport _ hne))
    have hlim_rhs : Filter.Tendsto (fun m => (a ^ 2 * (a ^ n)⁻¹ * E) / ∫ x,
        (((b m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x) ^ 2)
        Filter.atTop (nhds (a ^ 2 * (E / ∫ x, (g x) ^ 2))) := (show a ^ 2 *
      (E / ∫ x, (g x) ^ 2) = (a ^ 2 * (a ^ n)⁻¹ * E) / ∫ x, (h x) ^ 2 by
        rw [hh_l2]; field_simp [ha0.ne', hg_l2_pos.ne']) ▸ tendsto_const_nhds.div hu_l2_tend
      hh_l2_pos.ne'
    refine ge_of_tendsto hlim_rhs ?_
    filter_upwards [hu_l2_tend.eventually (lt_mem_nhds hh_l2_pos)] with m hum_pos
    exact (dirichletFirstEig_le_rayleigh (hu_props m).1 (hu_props m).2.1 (hu_props m).2.2.1
      hum_pos).trans (div_le_div_of_nonneg_right ((hu_props m).2.2.2.trans hh_wle) hum_pos.le)
  have hlim0 : Filter.Tendsto (fun eps : ℝ => (1 + eps) ^ 2 * (E / ∫ x, (g x) ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (E / ∫ x, (g x) ^ 2)) := by
    simpa using ((by fun_prop : Continuous fun eps : ℝ => (1 + eps) ^ 2 *
      (E / ∫ x, (g x) ^ 2)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  exact ge_of_tendsto hlim0 (eventually_nhdsWithin_of_forall fun x hx => heps x hx)

/-- Rayleigh-quotient form of the Faber–Krahn inequality for any `f` in `C_c^∞` whose support
has volume at most `volume (Metric.ball 0 R)`. -/
theorem faber_krahn_rayleigh_le {n : ℕ} {R : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cd : ContDiff ℝ (⊤ : ℕ∞) f) (hf_cs : HasCompactSupport f)
    (hf_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin n), (f x) ^ 2)
    (hvol : volume (tsupport f) ≤ volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)) :
    dirichletFirstEig (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) ≤
      (∫ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ f x‖ ^ 2) /
        (∫ x : EuclideanSpace ℝ (Fin n), (f x) ^ 2) := by
  have hR : 0 < R := lt_of_not_ge fun hle => ((isOpen_ne_fun hf_cd.continuous continuous_const
    ).measure_pos volume (Function.support_nonempty_iff.mpr fun h0 => hf_pos.ne'
      (by simp [h0]))).ne' (le_antisymm ((measure_mono (subset_tsupport f)).trans
      (hvol.trans_eq (by rw [Metric.ball_eq_empty.mpr hle, measure_empty]))) bot_le)
  rcases eq_or_ne n 0 with rfl | _
  · exact dirichletFirstEig_le_rayleigh hf_cd hf_cs (fun x _ =>
      Metric.mem_ball.mpr (by simpa [Subsingleton.elim x 0] using hR)) hf_pos
  refine le_of_forall_pos_le_add fun eps heps => ?_
  obtain ⟨u, hu_cd, hu_cs, hu_ts, hu_nn, hu_pos, hu_lt⟩ :=
    exists_nonneg_rayleigh_lt hf_cd hf_cs hf_pos heps
  obtain ⟨g, hg_cont, _, hg_zero, hg_l2, hg_heat⟩ := exists_radial_heat_maximizer hR hu_cd hu_cs
    hu_nn ((measure_mono ((subset_tsupport u).trans hu_ts)).trans hvol)
  have hg_cs : HasCompactSupport g := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 R) fun x hx => Classical.byContradiction fun hgt => hx (hg_zero x
      (not_le.mp (by simpa [Metric.mem_closedBall, dist_zero_right] using hgt)).le)
  obtain ⟨hg_wint, hg_wle⟩ := fourier_weighted_l2_le_grad_l2 hu_cd hu_cs hg_cont hg_cs hg_l2 hg_heat
  exact ((dirichletFirstEig_ball_le_of_fourier_le hg_cont hg_zero (hg_l2 ▸ hu_pos) hg_wint
    hg_wle).trans_eq (by rw [hg_l2])).trans hu_lt.le

/-- If `Omega` has nonempty interior, the Rayleigh-quotient set defining
`dirichletFirstEig Omega` is nonempty. -/
theorem dirichletFirstEig_set_nonempty {n : ℕ} {Omega : Set (EuclideanSpace ℝ (Fin n))}
    (hOmega : (interior Omega).Nonempty) :
    {q : ℝ | ∃ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ Omega ∧ (0 < ∫ x, (f x) ^ 2) ∧
      q = (∫ x, ‖fderiv ℝ f x‖ ^ 2) / (∫ x, (f x) ^ 2)}.Nonempty := by
  obtain ⟨x0, hx0⟩ := hOmega
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x0 hx0
  let b : ContDiffBump x0 := ⟨r / 3, r / 2, by positivity, by linarith⟩
  exact ⟨_, b, b.contDiff, b.hasCompactSupport, (closure_minimal (b.support_eq.subset.trans
    Metric.ball_subset_closedBall) Metric.isClosed_closedBall).trans ((Metric.closedBall_subset_ball
      (by dsimp only [b]; linarith)).trans (hball.trans interior_subset)),
    (b.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (b.hasCompactSupport.comp_left (zero_pow two_ne_zero)) (fun _ => sq_nonneg _) (x := x0)
      (by simp [b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))]), rfl⟩

/-- **Faber–Krahn inequality** for the first Dirichlet Laplacian eigenvalue on
`EuclideanSpace ℝ (Fin n)` (`n : ℕ`). Requires `(interior Omega).Nonempty` so the
Rayleigh-quotient set defining `dirichletFirstEig Omega` is nonempty (avoiding empty
`Real.sInf = 0`). -/
theorem faber_krahn_dirichletFirstEig {n : ℕ} {Omega : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    (hOmega : (interior Omega).Nonempty)
    (hvol : volume Omega ≤ volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)) :
    dirichletFirstEig (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) ≤ dirichletFirstEig Omega :=
  le_csInf (dirichletFirstEig_set_nonempty hOmega) fun _ ⟨_, hcd, hcs, hsupp, hpos, hq⟩ =>
    hq ▸ faber_krahn_rayleigh_le hcd hcs hpos ((measure_mono hsupp).trans hvol)

/-- Open-domain corollary of `faber_krahn_dirichletFirstEig`. -/
theorem faber_krahn_dirichletFirstEig_of_open {n : ℕ}
    {Omega : Set (EuclideanSpace ℝ (Fin n))} (hopen : IsOpen Omega) (hne : Omega.Nonempty)
    {R : ℝ} (hvol : volume Omega ≤ volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)) :
    dirichletFirstEig (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) ≤ dirichletFirstEig Omega :=
  faber_krahn_dirichletFirstEig (hopen.interior_eq.symm ▸ hne) hvol

/-- One-dimensional Poincaré inequality on `[-1, 1]`: for `g ∈ C^∞` vanishing for `1 ≤ |t|`,
`∫ (g t) ^ 2 ≤ 4 * ∫ (deriv g t) ^ 2`. -/
private theorem poincare_interval_neg_one_one {g : ℝ → ℝ} (hg_cd : ContDiff ℝ (⊤ : ℕ∞) g)
    (hg0 : ∀ t : ℝ, 1 ≤ |t| → g t = 0) :
    ∫ t : ℝ, (g t) ^ 2 ≤ 4 * ∫ t : ℝ, (deriv g t) ^ 2 := by
  have hdg_supp : HasCompactSupport (fun t : ℝ => (deriv g t) ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      fun t ht => Classical.byContradiction fun hnot => ht ?_
    have hgt : 1 < |t| := lt_abs.mpr (by
      rw [Set.mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with h | h <;> [right; left] <;> linarith)
    simp [(show g =ᶠ[nhds t] 0 from Filter.eventually_of_mem
      ((isOpen_lt continuous_const continuous_abs).mem_nhds hgt) fun s hs => hg0 s hs.le).deriv_eq]
  have hDc : Continuous fun t : ℝ => (g t) ^ 2 + 2 * t * g t * deriv g t :=
    (hg_cd.continuous.pow 2).add (((continuous_const.mul continuous_id).mul hg_cd.continuous).mul
      (hg_cd.continuous_deriv (by simp)))
  have hD0 : ∫ t in (-1 : ℝ)..1, ((g t) ^ 2 + 2 * t * g t * deriv g t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ((hasDerivAt_id t).mul
      (((hg_cd.differentiable (by simp)).differentiableAt (x := t)).hasDerivAt.pow 2)).congr_deriv
      (by dsimp only [Pi.mul_apply, Pi.pow_apply, id_eq, Nat.add_one_sub_one, pow_one]; ring))
      (hDc.intervalIntegrable (-1) 1)]
    simp [hg0 (-1) (by norm_num), hg0 1 (by norm_num)]
  have hge : ∫ t : ℝ, (g t) ^ 2 = ∫ s in (-1 : ℝ)..1, (g s) ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
    simp [hg0 t (by rcases ht with h | h <;> [rw [abs_of_nonpos]; rw [abs_of_pos]] <;> linarith)]
  have hDc_i : IntervalIntegrable (fun t => (g t) ^ 2 + 2 * t * g t * deriv g t) volume (-1) 1 :=
    hDc.intervalIntegrable (-1) 1
  have hdg_i : IntervalIntegrable (fun t => (deriv g t) ^ 2) volume (-1) 1 :=
    ((hg_cd.continuous_deriv (by simp)).pow 2).intervalIntegrable (-1) 1
  have hi := intervalIntegral.integral_mono_on (by norm_num)
    ((hg_cd.continuous.pow 2).intervalIntegrable (-1) 1) ((hDc_i.const_mul 2).add
      (hdg_i.const_mul 4)) fun t ht => by
        simp only [Pi.pow_apply]
        nlinarith [sq_nonneg (g t + 2 * t * deriv g t),
          mul_nonneg (show 0 ≤ 1 - t ^ 2 by nlinarith [ht.1, ht.2]) (sq_nonneg (deriv g t))]
  rw [intervalIntegral.integral_add (hDc_i.const_mul 2) (hdg_i.const_mul 4),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hD0] at hi
  have hle2 : ∫ t in (-1 : ℝ)..1, (deriv g t) ^ 2 ≤ ∫ t : ℝ, (deriv g t) ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact setIntegral_le_integral
      (((hg_cd.continuous_deriv (by simp)).pow 2).integrable_of_hasCompactSupport hdg_supp)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  simp only [Pi.pow_apply] at hi
  linarith

end FaberKrahn

section Examples

-- Necessity of `(interior Omega).Nonempty`: `dirichletFirstEig ∅ = 0` by empty `sInf`.
private example : dirichletFirstEig (∅ : Set (EuclideanSpace ℝ (Fin 1))) = 0 := by
  rw [show dirichletFirstEig (∅ : Set (EuclideanSpace ℝ (Fin 1))) = sInf ∅ from
    congrArg sInf (Set.eq_empty_of_forall_notMem fun _ ⟨f, _, _, hts, hpos, _⟩ => by
      have hf0 : f = 0 := funext fun x => Classical.byContradiction fun h =>
        hts (subset_tsupport f h)
      simp [hf0] at hpos), Real.sInf_empty]

-- Quantitative 1D check: `1 / 4 ≤ dirichletFirstEig (ball 0 1)`.
private example :
    (1 / 4 : ℝ) ≤ dirichletFirstEig (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  refine le_csInf (dirichletFirstEig_set_nonempty ⟨0, (Metric.isOpen_ball (α := EuclideanSpace ℝ
    (Fin 1))).interior_eq.symm ▸ Metric.mem_ball_self zero_lt_one⟩) ?_
  rintro _ ⟨f, hf_cd, hf_cs, hts, hf_pos, rfl⟩
  let e1 : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := EuclideanSpace.single 0
      map_add' := fun _ _ => PiLp.ext fun i => by simp [Fin.eq_zero i]
      map_smul' := fun _ _ => PiLp.ext fun i => by simp [Fin.eq_zero i]
      invFun := fun x => x 0, left_inv := fun _ => by simp
      right_inv := fun x => PiLp.ext fun i => by simp [Fin.eq_zero i]
      norm_map' := fun _ => by simp }
  have hg0 (t : ℝ) (ht : 1 ≤ |t|) : f (e1 t) = 0 := Classical.byContradiction fun h => by
    have hm := mem_ball_zero_iff.mp (hts (subset_tsupport f h))
    linarith [e1.norm_map t, Real.norm_eq_abs t]
  have hgcd : ContDiff ℝ (⊤ : ℕ∞) (f ∘ e1) := hf_cd.comp e1.toContinuousLinearEquiv.contDiff
  have hdg (t : ℝ) : |deriv (f ∘ e1) t| ≤ ‖fderiv ℝ f (e1 t)‖ := (((hf_cd.differentiable
    (by simp)).differentiableAt (x := e1 t)).hasFDerivAt.comp_hasDerivAt t (by simpa [one_smul]
      using (e1.toContinuousLinearEquiv : ℝ →L[ℝ] EuclideanSpace ℝ
        (Fin 1)).hasFDerivAt.hasDerivAt)).deriv ▸
    ((fderiv ℝ f (e1 t)).le_opNorm (e1 1)).trans_eq (by simp [e1.norm_map])
  have hgf_int : Integrable (fun t : ℝ => ‖fderiv ℝ f (e1 t)‖ ^ 2) := (e1.measurePreserving
    |>.integrable_comp_emb e1.toHomeomorph.measurableEmbedding).mpr (((hf_cd.continuous_fderiv
      (by simp)).norm.pow 2).integrable_of_hasCompactSupport ((hf_cs.fderiv ℝ).norm.comp_left
      (zero_pow two_ne_zero)))
  have hdg_int : Integrable (fun t : ℝ => (deriv (f ∘ e1) t) ^ 2) := hgf_int.mono'
    ((hgcd.continuous_deriv (by simp)).pow 2).aestronglyMeasurable (Filter.Eventually.of_forall
      fun t => (Real.norm_of_nonneg (sq_nonneg _)).symm ▸
        (sq_abs (deriv (f ∘ e1) t) ▸ pow_le_pow_left₀ (abs_nonneg _) (hdg t) 2))
  have h4 := (poincare_interval_neg_one_one hgcd hg0).trans (mul_le_mul_of_nonneg_left
    (integral_mono hdg_int hgf_int fun t => sq_abs (deriv (f ∘ e1) t) ▸
      pow_le_pow_left₀ (abs_nonneg _) (hdg t) 2) (by norm_num))
  rw [le_div_iff₀ hf_pos, ← e1.measurePreserving.integral_comp e1.toHomeomorph.measurableEmbedding
    (fun x => (f x) ^ 2), ← e1.measurePreserving.integral_comp e1.toHomeomorph.measurableEmbedding
    (fun x => ‖fderiv ℝ f x‖ ^ 2)]
  dsimp only [Function.comp_apply] at h4
  linarith

-- Non-radial witness in `ℝ^2`: `vol (0, 1)^2 = 1 ≤ π = vol (ball 0 1)`.
private example :
    let sq : Set (EuclideanSpace ℝ (Fin 2)) :=
      WithLp.equiv 2 (Fin 2 → ℝ) ⁻¹' Set.pi Set.univ fun _ : Fin 2 => Set.Ioo (0 : ℝ) 1
    dirichletFirstEig (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ≤ dirichletFirstEig sq := by
  intro sq
  have hopen : IsOpen sq :=
    (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo).preimage (PiLp.continuous_ofLp 2 _)
  have hvol_sq : volume sq = 1 := by
    rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
      hopen.measurableSet.nullMeasurableSet, show WithLp.toLp 2 ⁻¹' sq = Set.pi Set.univ fun _ :
      Fin 2 => Set.Ioo (0 : ℝ) 1 from rfl, volume_pi, Measure.pi_pi, Finset.prod_eq_one]
    exact fun _ _ => by simp [Real.volume_Ioo]
  have hvol_ball : (1 : ℝ≥0∞) ≤ volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [EuclideanSpace.volume_ball]
    norm_num
    rw [_root_.sq]
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal √Real.pi := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi]))
    simpa using mul_le_mul' h1 h1
  exact faber_krahn_dirichletFirstEig_of_open hopen ⟨WithLp.toLp 2 (fun _ => 1 / 2),
    fun _ _ => by norm_num⟩ (hvol_sq.le.trans hvol_ball)

end Examples

end Cslib.ForMathlib.Analysis
