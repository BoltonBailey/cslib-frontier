/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Rank
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Computability.Communication.LogRankDiscrepancyProtocol.SpectralDiscrepancy
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Sheppard
import CslibFrontier.Tactic.RealLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shared Real Gaussian Hyperplane Rounding Engine

This module provides the shared Lovett–Sheppard SVD and Gaussian hyperplane-rounding engine used
by both `CslibFrontier.Computability.Communication.LogRankUpperBound` and
`CslibFrontier.Computability.Communication.LogRankDiscrepancyProtocol.MinorityContraction`:

* `BalancedEmbedding` & `exists_balanced_embedding`: balanced SVD factorization from `realSVD`
  (`SpectralDiscrepancy.lean`) followed by Markov truncation onto `3 / 4`-sized row/column subsets.
* `exists_subrectangle_density_halved`: single density-halving step via orthogonal unit padding
  and `⌈3 π (ln 2) L²⌉` independent standard Gaussian hyperplanes using Sheppard's formula
  (`ProbabilityTheory.measureReal_stdGaussian_zero_mem_uIoc_eq_arccos`).

## Implementation notes

* Keeping this module independent of `LogRankUpperBound`, `BasisZeroing`, and `MinorityContraction`
  allows both `LogRankUpperBound` and `MinorityContraction` to import it privately with zero
  duplication of SVD or Sheppard hyperplane-rounding helpers.
* All internal Gaussian-measure, padding, and expectation helpers remain `private` here.

## Main definitions

* `Cslib.Communication.BalancedEmbedding`

## Main results

* `Cslib.Communication.card_filter_false_add_card_filter_true`
* `Cslib.Communication.exists_balanced_embedding`
* `Cslib.Communication.exists_subrectangle_density_halved`

## References

* [S. Lovett, *Communication is Bounded by Root of Rank*][Lovett2016]
* [W. F. Sheppard, *On the application of the theory of error to cases of normal distribution
  and normal correlation*][Sheppard1899]
-/

public section

namespace Cslib.Communication

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix RealInnerProductSpace Interval

section RealGaussianRounding

/-- Partitioning `S ×ˢ T` by the value of a Boolean function `f` splits `#S * #T` into its `false`
and `true` entry counts. -/
theorem card_filter_false_add_card_filter_true {X Y : Type*} (f : X → Y → Bool)
    (S : Finset X) (T : Finset Y) :
    #((S ×ˢ T).filter fun q => f q.1 q.2 = false) +
      #((S ×ˢ T).filter fun q => f q.1 q.2 = true) = #S * #T := by
  classical
  simpa only [Bool.not_eq_false, Finset.card_product] using
    Finset.card_filter_add_card_filter_not (s := S ×ˢ T) (p := fun q => f q.1 q.2 = false)

/-- Number of independent Gaussian hyperplanes `⌈3 π (ln 2) L²⌉` used to halve minority density. -/
private noncomputable def hyperplaneCount (L2 : ℝ) : ℕ :=
  Nat.ceil (3 * Real.pi * Real.log 2 * L2)

/-- Event that all `T` Gaussian hyperplanes place `uhat q.1` in the nonnegative half-space and
`vhat q.2` in the strictly negative half-space. -/
private def hyperplaneEvent {X Y ι : Type*} [Fintype ι] {T : ℕ}
    (uhat : X → EuclideanSpace ℝ ι) (vhat : Y → EuclideanSpace ℝ ι) (q : X × Y) :
    Set (Fin T → EuclideanSpace ℝ ι) :=
  Set.univ.pi fun _ : Fin T => {g | 0 ≤ ⟪uhat q.1, g⟫ ∧ ⟪vhat q.2, g⟫ < 0}

/-- One-sided Sheppard formula: for unit vectors `u` and `v` in `EuclideanSpace ℝ ι` and a
standard Gaussian vector `g`, `P(0 ≤ ⟪u, g⟫ ∧ ⟪v, g⟫ < 0) = arccos ⟪u, v⟫ / (2 * π)`. -/
private theorem measureReal_stdGaussian_nonneg_neg_eq {ι : Type*} [Fintype ι]
    {u v : EuclideanSpace ℝ ι} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (stdGaussian (EuclideanSpace ℝ ι)).real {g | 0 ≤ ⟪u, g⟫ ∧ ⟪v, g⟫ < 0} =
      Real.arccos ⟪u, v⟫ / (2 * Real.pi) := by
  set μ := stdGaussian (EuclideanSpace ℝ ι)
  let S₁ : Set (EuclideanSpace ℝ ι) := {g | 0 ≤ ⟪u, g⟫ ∧ ⟪v, g⟫ < 0}
  let S₂ : Set (EuclideanSpace ℝ ι) := {g | ⟪u, g⟫ < 0 ∧ 0 ≤ ⟪v, g⟫}
  have hmeas (w : EuclideanSpace ℝ ι) : Measurable (fun g => ⟪w, g⟫) := by fun_prop
  have hS₁ : MeasurableSet S₁ :=
    (measurableSet_le measurable_const (hmeas u)).inter
      (measurableSet_lt (hmeas v) measurable_const)
  have hS₂ : MeasurableSet S₂ :=
    (measurableSet_lt (hmeas u) measurable_const).inter
      (measurableSet_le measurable_const (hmeas v))
  have hdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.1 h2.1
  have hsum : μ.real S₁ + μ.real S₂ = Real.arccos ⟪u, v⟫ / Real.pi := by
    rw [← measureReal_union hdisj hS₂, show S₁ ∪ S₂ = {g | (0 : ℝ) ∈ Ι ⟪u, g⟫ ⟪v, g⟫} by
      ext g
      simp only [Set.mem_union, Set.mem_ofPred_eq, S₁, S₂, Set.mem_uIoc]
      tauto]
    exact measureReal_stdGaussian_zero_mem_uIoc_eq_arccos hu hv
  have hnull (w : EuclideanSpace ℝ ι) (hw : ‖w‖ = 1) : μ {g | ⟪w, g⟫ = 0} = 0 :=
    nonpos_iff_eq_zero.mp <| by
      simpa using stdGaussian_inner_mem_le (norm_ne_zero_iff.mp (by simp [hw]))
        (measurableSet_singleton (0 : ℝ))
  have hsym : μ.real S₁ = μ.real S₂ := by
    have hmp : MeasurePreserving (Neg.neg : EuclideanSpace ℝ ι → _) μ μ :=
      ⟨measurable_neg, by
        simpa using ProbabilityTheory.stdGaussian_map
          (LinearIsometryEquiv.neg ℝ : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)⟩
    rw [← hmp.measureReal_preimage hS₁.nullMeasurableSet, measureReal_def, measureReal_def]
    refine congrArg ENNReal.toReal <| measure_congr ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_union_null (hnull u hu) (hnull v hv))] with g hg
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or] at hg
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S₁, S₂, inner_neg_right, Left.nonneg_neg_iff,
      neg_lt_zero]
    grind
  change μ.real S₁ = Real.arccos ⟪u, v⟫ / (2 * Real.pi)
  rw [mul_comm 2, ← div_div]
  linarith

/-- Markov's inequality on a finite type: at least `3 / 4` of elements have `g x ≤ 4 * μ`. -/
private theorem three_quarters_card_le_filter {α : Type*} [Fintype α]
    (g : α → ℝ) (hg : ∀ x, 0 ≤ g x) {μ : ℝ} (hμ : 0 < μ)
    (hsum : ∑ x : α, g x ≤ (Fintype.card α : ℝ) * μ) :
    (3 / 4 : ℝ) * (Fintype.card α : ℝ) ≤ (#(Finset.univ.filter fun x => g x ≤ 4 * μ) : ℝ) := by
  classical
  set S : Finset α := Finset.univ.filter fun x => g x ≤ 4 * μ
  have hbad : (#(Finset.univ \ S) : ℝ) * (4 * μ) ≤ ∑ x : α, g x := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact (Finset.sum_le_sum fun x hx => le_of_lt (by simpa [S] using hx)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hg x)
  have hadd : (#(Finset.univ \ S) : ℝ) + (#S : ℝ) = (Fintype.card α : ℝ) := by
    exact_mod_cast (Finset.card_univ (α := α) ▸
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S))
  nlinarith

/-- Average squared-norm bound for SVD-scaled singular vectors `√(σ k) * s * w k z`. -/
private theorem sum_svd_scaled_sq_le {α ι : Type*} [Fintype α] {P : Finset ι} {σ : ι → ℝ}
    {w : ι → α → ℝ} (hσ : ∀ k ∈ P, 0 < σ k) (hw : ∀ k ∈ P, ∑ x : α, w k x ^ 2 = 1)
    {s n1 n2 p R : ℝ} (hn1 : 0 < n1) (hn2 : 0 < n2)
    (hs : s ^ 2 = √(n1 / n2)) (hsum_σ : ∑ k ∈ P, σ k ≤ √(p * R * n1 * n2)) :
    ∑ x : α, ∑ k : P, (√(σ k.val) * s * w k.val x) ^ 2 ≤ n1 * √(p * R) := by
  have hsum : ∑ x : α, ∑ k : P, (√(σ k.val) * s * w k.val x) ^ 2 = s ^ 2 * ∑ k ∈ P, σ k := by
    rw [Finset.sum_comm, ← Finset.sum_coe_sort P, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [mul_pow, Real.sq_sqrt (hσ k.val k.property).le, ← Finset.mul_sum,
      hw k.val k.property, mul_one, mul_comm]
  rw [hsum, hs]
  refine (mul_le_mul_of_nonneg_left hsum_σ (Real.sqrt_nonneg _)).trans_eq ?_
  rw [← Real.sqrt_mul (by positivity), show n1 / n2 * (p * R * n1 * n2) = n1 ^ 2 * (p * R) by
    field_simp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn1.le]

/-- Balanced SVD embedding of `f` after Markov truncation onto `3 / 4`-sized row/column subsets. -/
structure BalancedEmbedding {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) (R : ℕ) (p : ℝ) where
  /-- Active singular-value index set. -/
  index : Finset X
  /-- Left embedding vectors indexed by `X`. -/
  leftVec : X → index → ℝ
  /-- Right embedding vectors indexed by `Y`. -/
  rightVec : Y → index → ℝ
  /-- Truncated row subset of density at least `3 / 4`. -/
  rows : Finset X
  /-- Truncated column subset of density at least `3 / 4`. -/
  cols : Finset Y
  /-- Exact inner-product reconstruction of `communicationMatrix ℝ f`. -/
  dot_eq : ∀ x y, ∑ k : index, leftVec x k * rightVec y k = communicationMatrix ℝ f x y
  /-- Row subset lower bound. -/
  card_rows : (3 / 4 : ℝ) * (Fintype.card X : ℝ) ≤ (#rows : ℝ)
  /-- Column subset lower bound. -/
  card_cols : (3 / 4 : ℝ) * (Fintype.card Y : ℝ) ≤ (#cols : ℝ)
  /-- Squared Euclidean norm bound on `rows`. -/
  left_norm_le : ∀ x ∈ rows, ∑ k : index, leftVec x k ^ 2 ≤ 4 * √(p * R)
  /-- Squared Euclidean norm bound on `cols`. -/
  right_norm_le : ∀ y ∈ cols, ∑ k : index, rightVec y k ^ 2 ≤ 4 * √(p * R)

/-- Balanced SVD embedding with Markov truncation onto subsets of relative size at least `3 / 4`. -/
theorem exists_balanced_embedding {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (f : X → Y → Bool) (R : ℕ) {p : ℝ}
    (hp : p = (#{q : X × Y | f q.1 q.2 = true} : ℝ) /
      ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)))
    (hR : (communicationMatrix ℝ f).rank ≤ R)
    (hp0 : 0 < (#{q : X × Y | f q.1 q.2 = true} : ℝ)) :
    Nonempty (BalancedEmbedding f R p) := by
  classical
  set M := communicationMatrix ℝ f
  set nx : ℝ := (Fintype.card X : ℝ)
  set ny : ℝ := (Fintype.card Y : ℝ)
  have hnx : 0 < nx := Nat.cast_pos.mpr Fintype.card_pos
  have hny : 0 < ny := Nat.cast_pos.mpr Fintype.card_pos
  set N1 : ℝ := (#{q : X × Y | f q.1 q.2 = true} : ℝ)
  have hp_pos : 0 < p := hp ▸ div_pos hp0 (mul_pos hnx hny)
  have hR_pos : 0 < (R : ℝ) := Nat.cast_pos.mpr <| Nat.pos_of_ne_zero fun hR0 => by
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hp0)
    exact absurd
      (congrFun (congrFun (Matrix.rank_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hR0 ▸ hR))) q.1) q.2)
      (by simp [M, (Finset.mem_filter.mp hq).2])
  let svd := realSVD M
  have hsum_σ' : ∑ k ∈ svd.indices, svd.singularValue k ≤ √(p * R * nx * ny) :=
    (Real.le_sqrt_of_sq_le svd.sq_sum_le_rank_mul_frob).trans <| Real.sqrt_le_sqrt <| by
      rw [show ∑ x, ∑ y, M x y ^ 2 = (#{q : X × Y | f q.1 q.2 = true} : ℝ) by
        rw [← Fintype.sum_prod_type', ← Finset.sum_boole]
        exact Finset.sum_congr rfl fun q _ => by cases h : f q.1 q.2 <;> simp [M, h],
        hp, show N1 / (nx * ny) * R * nx * ny = R * N1 by field_simp]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hR) hp0.le
  set c : ℝ := √(√(nx / ny))
  have hc_sq : c ^ 2 = √(nx / ny) := Real.sq_sqrt (Real.sqrt_nonneg _)
  let a : X → svd.indices → ℝ := fun x k => √(svd.singularValue k.val) * c * svd.leftVec k.val x
  let b : Y → svd.indices → ℝ := fun y k => √(svd.singularValue k.val) * c⁻¹ * svd.rightVec k.val y
  have hsqrt_pos : 0 < √(p * R) := by positivity
  refine ⟨⟨svd.indices, a, b,
    Finset.univ.filter fun x => ∑ k : svd.indices, a x k ^ 2 ≤ 4 * √(p * R),
    Finset.univ.filter fun y => ∑ k : svd.indices, b y k ^ 2 ≤ 4 * √(p * R),
    fun x y => ?_,
    three_quarters_card_le_filter _ (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hsqrt_pos
      (sum_svd_scaled_sq_le svd.singularValue_pos svd.leftVec_norm_sq hnx hny hc_sq hsum_σ'),
    three_quarters_card_le_filter _ (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hsqrt_pos
      (sum_svd_scaled_sq_le svd.singularValue_pos svd.rightVec_norm_sq hny hnx
        (by rw [inv_pow, hc_sq, ← Real.sqrt_inv, inv_div]) (by rwa [mul_right_comm])),
    fun _ hx => (Finset.mem_filter.mp hx).2, fun _ hy => (Finset.mem_filter.mp hy).2⟩⟩
  change ∑ k, a x k * b y k = M x y
  rw [svd.reconstruct x y, ← Finset.sum_coe_sort svd.indices]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [a, b]
  linear_combination svd.leftVec k.val x * svd.rightVec k.val y *
    (c * c⁻¹ * Real.mul_self_sqrt (svd.singularValue_pos k.val k.property).le +
      svd.singularValue k.val * mul_inv_cancel₀ (show (0 : ℝ) < c by positivity).ne')

/-- Norm-one helper for orthogonally padded vectors in `EuclideanSpace`. -/
private theorem sum_div_sq_add_pad_eq_one {P Q : Type*} [Fintype P] [Fintype Q] [DecidableEq Q]
    (w : P → ℝ) (q₀ : Q) {L L2 : ℝ} (hL2 : 0 < L2) (hL_sq : L ^ 2 = L2)
    (hle : ∑ k : P, w k ^ 2 ≤ L2) :
    (∑ k : P, (w k / L) ^ 2) +
      ∑ q : Q, (if q = q₀ then √(L2 - ∑ k : P, w k ^ 2) / L else 0) ^ 2 = 1 := by
  simp only [apply_ite (· ^ 2), zero_pow two_ne_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, div_pow, Real.sq_sqrt (sub_nonneg.mpr hle), hL_sq, ← Finset.sum_div,
    ← add_div, add_sub_cancel, div_self hL2.ne']

/-- Orthogonal norm padding of bounded-norm vectors to unit vectors in
`EuclideanSpace ℝ (P ⊕ X ⊕ Y)` preserving inner products up to `L2⁻¹`. -/
private theorem exists_unit_padded_vectors {X Y P : Type*} [Fintype X] [Fintype Y] [Fintype P]
    {M : Matrix X Y ℝ} {a : X → P → ℝ} {b : Y → P → ℝ}
    {X₁ : Finset X} {Y₁ : Finset Y} {L2 : ℝ} (hL2 : 0 < L2)
    (hab : ∀ x y, ∑ k : P, a x k * b y k = M x y)
    (ha : ∀ x ∈ X₁, ∑ k : P, a x k ^ 2 ≤ L2) (hb : ∀ y ∈ Y₁, ∑ k : P, b y k ^ 2 ≤ L2) :
    ∃ (uhat : X → EuclideanSpace ℝ (P ⊕ X ⊕ Y)) (vhat : Y → EuclideanSpace ℝ (P ⊕ X ⊕ Y)),
      (∀ x ∈ X₁, ‖uhat x‖ = 1) ∧
      (∀ y ∈ Y₁, ‖vhat y‖ = 1) ∧
      (∀ x y, ⟪uhat x, vhat y⟫ = M x y / L2) := by
  classical
  set L : ℝ := √L2
  have hL_sq : L ^ 2 = L2 := Real.sq_sqrt hL2.le
  let uhat : X → EuclideanSpace ℝ (P ⊕ X ⊕ Y) := fun x => WithLp.toLp 2 fun z =>
    match z with
    | Sum.inl k => a x k / L
    | Sum.inr (Sum.inl x') => if x' = x then √(L2 - ∑ k : P, a x k ^ 2) / L else 0
    | Sum.inr (Sum.inr _) => 0
  let vhat : Y → EuclideanSpace ℝ (P ⊕ X ⊕ Y) := fun y => WithLp.toLp 2 fun z =>
    match z with
    | Sum.inl k => b y k / L
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr y') => if y' = y then √(L2 - ∑ k : P, b y k ^ 2) / L else 0
  refine ⟨uhat, vhat, fun x hx => ?_, fun y hy => ?_, fun x y => ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq]
    simpa only [uhat, Fintype.sum_sum_type, zero_pow two_ne_zero, Finset.sum_const_zero,
      add_zero] using sum_div_sq_add_pad_eq_one (a x) x hL2 hL_sq (ha x hx)
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq]
    simpa only [vhat, Fintype.sum_sum_type, zero_pow two_ne_zero, Finset.sum_const_zero,
      zero_add] using sum_div_sq_add_pad_eq_one (b y) y hL2 hL_sq (hb y hy)
  · rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, ← hab x y, ← hL_sq, sum_div]
    simp only [star_trivial, dotProduct, uhat, vhat, Fintype.sum_sum_type, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, div_mul_div_comm, ← sq]

/-- Combined exponential decay bound for `hyperplaneCount L2` independent Gaussian hyperplanes. -/
private theorem arccos_inv_div_two_pi_pow_le {L2 : ℝ} (hL2_ge : 1 ≤ L2) :
    (Real.arccos (1 / L2) / (2 * Real.pi)) ^ hyperplaneCount L2 ≤
      (1 / 4 : ℝ) ^ hyperplaneCount L2 * (1 / 64 : ℝ) := by
  have hsin := Real.sin_le (Real.arcsin_nonneg.mpr (by positivity : (0 : ℝ) ≤ 1 / L2))
  rw [Real.sin_arcsin (by linarith [show (0 : ℝ) < 1 / L2 by positivity])
    (div_le_one_of_le₀ hL2_ge (by positivity))] at hsin
  have hstep : Real.arccos (1 / L2) / (2 * Real.pi) ≤ (1 / 4) * Real.exp (-2 / (Real.pi * L2)) :=
    (div_le_div_of_nonneg_right
      (by linarith [Real.arccos_eq_pi_div_two_sub_arcsin (1 / L2)]) (by positivity)).trans <|
      (show (Real.pi / 2 - 1 / L2) / (2 * Real.pi) = (1 / 4) * (-2 / (Real.pi * L2) + 1) by
        field_simp
        ring) ▸ mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by norm_num)
  refine (pow_le_pow_left₀ (div_nonneg (Real.arccos_nonneg _) (by positivity)) hstep _).trans ?_
  have hTge : 3 * Real.pi * Real.log 2 * L2 ≤ (hyperplaneCount L2 : ℝ) := Nat.le_ceil _
  have := Real.pi_pos
  real_log [hTge]

/-- Expectation lower bound for the `hyperplaneCount L2`-hyperplane witness `Z₀ - (2 / p) * Z₁`. -/
private theorem exists_hyperplane_witness {X Y ι : Type*} [Fintype X] [Fintype Y] [Fintype ι]
    (f : X → Y → Bool) {X₁ : Finset X} {Y₁ : Finset Y}
    {uhat : X → EuclideanSpace ℝ ι} {vhat : Y → EuclideanSpace ℝ ι}
    {p L2 : ℝ} (hp_pos : 0 < p) (hL2_ge : 1 ≤ L2)
    (hu : ∀ x ∈ X₁, ‖uhat x‖ = 1) (hv : ∀ y ∈ Y₁, ‖vhat y‖ = 1)
    (huv : ∀ x y, ⟪uhat x, vhat y⟫ = communicationMatrix ℝ f x y / L2)
    (hS₀ : (1 / 16 : ℝ) * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) ≤
      (#((X₁ ×ˢ Y₁).filter fun q => f q.1 q.2 = false) : ℝ))
    (hS₁ : (#((X₁ ×ˢ Y₁).filter fun q => f q.1 q.2 = true) : ℝ) ≤
      p * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) :
    ∃ ω : Fin (hyperplaneCount L2) → EuclideanSpace ℝ ι,
      (1 / 32 : ℝ) * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
          (1 / 4 : ℝ) ^ hyperplaneCount L2 ≤
        (∑ q ∈ (X₁ ×ˢ Y₁).filter fun q => f q.1 q.2 = false,
          (hyperplaneEvent (T := hyperplaneCount L2) uhat vhat q).indicator (fun _ => (1 : ℝ)) ω) -
        (2 / p) * (∑ q ∈ (X₁ ×ˢ Y₁).filter fun q => f q.1 q.2 = true,
          (hyperplaneEvent (T := hyperplaneCount L2) uhat vhat q).indicator
            (fun _ => (1 : ℝ)) ω) := by
  classical
  set T := hyperplaneCount L2
  let Ev := hyperplaneEvent (T := T) uhat vhat
  let μT : Measure (Fin T → EuclideanSpace ℝ ι) :=
    Measure.pi fun _ : Fin T => stdGaussian (EuclideanSpace ℝ ι)
  have hEv_meas (q : X × Y) : MeasurableSet (Ev q) := MeasurableSet.univ_pi fun _ =>
    (measurableSet_le measurable_const (by fun_prop : Measurable fun g => ⟪uhat q.1, g⟫)).inter
      (measurableSet_lt (by fun_prop : Measurable fun g => ⟪vhat q.2, g⟫) measurable_const)
  have hEv_prob (q : X × Y) (hqx : q.1 ∈ X₁) (hqy : q.2 ∈ Y₁) :
      μT.real (Ev q) =
        (Real.arccos (communicationMatrix ℝ f q.1 q.2 / L2) / (2 * Real.pi)) ^ T := by
    dsimp only [Ev, hyperplaneEvent, μT]
    rw [measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, ← measureReal_def,
      measureReal_stdGaussian_nonneg_neg_eq (hu q.1 hqx) (hv q.2 hqy), huv q.1 q.2]
  let S₀ := (X₁ ×ˢ Y₁).filter fun q => f q.1 q.2 = false
  let S₁ := (X₁ ×ˢ Y₁).filter fun q => f q.1 q.2 = true
  have hint_sum (S : Finset (X × Y)) :
      Integrable (fun ω => ∑ q ∈ S, (Ev q).indicator (fun _ => (1 : ℝ)) ω) μT :=
    integrable_finsetSum S fun q _ => (integrable_const (1 : ℝ)).indicator (hEv_meas q)
  have hint_sum_eq (S : Finset (X × Y)) :
      ∫ ω, (∑ q ∈ S, (Ev q).indicator (fun _ => (1 : ℝ)) ω) ∂μT = ∑ q ∈ S, μT.real (Ev q) := by
    rw [integral_finsetSum S fun q _ => (integrable_const (1 : ℝ)).indicator (hEv_meas q)]
    exact Finset.sum_congr rfl fun q _ => by
      rw [integral_indicator_const _ (hEv_meas q), smul_eq_mul, mul_one]
  have hZ₀_exp : ∑ q ∈ S₀, μT.real (Ev q) = (#S₀ : ℝ) * (1 / 4 : ℝ) ^ T := by
    refine (Finset.sum_congr rfl fun q hq => ?_).trans (by rw [Finset.sum_const, nsmul_eq_mul])
    obtain ⟨⟨hqx, hqy⟩, hfq⟩ := (Finset.mem_filter.mp hq).imp_left Finset.mem_product.mp
    rw [hEv_prob q hqx hqy]
    simp only [communicationMatrix_apply, hfq, Bool.false_eq_true, ↓reduceIte, zero_div,
      Real.arccos_zero, (show Real.pi / 2 / (2 * Real.pi) = 1 / 4 by real_log [Real.pi_pos])]
  have hZ₁_exp : ∑ q ∈ S₁, μT.real (Ev q) ≤ (#S₁ : ℝ) * ((1 / 4 : ℝ) ^ T * (1 / 64 : ℝ)) :=
    (Finset.sum_le_sum fun q hq => by
      obtain ⟨⟨hqx, hqy⟩, hfq⟩ := (Finset.mem_filter.mp hq).imp_left Finset.mem_product.mp
      simpa only [hEv_prob q hqx hqy, communicationMatrix_apply, hfq, ↓reduceIte] using
        arccos_inv_div_two_pi_pow_le hL2_ge).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  set target : ℝ := (1 / 32 : ℝ) * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * (1 / 4 : ℝ) ^ T
  let W : (Fin T → EuclideanSpace ℝ ι) → ℝ := fun ω =>
    (∑ q ∈ S₀, (Ev q).indicator (fun _ => (1 : ℝ)) ω) -
    (2 / p) * (∑ q ∈ S₁, (Ev q).indicator (fun _ => (1 : ℝ)) ω)
  have hintW : Integrable W μT := (hint_sum S₀).sub ((hint_sum S₁).const_mul (2 / p))
  have hle_int : target ≤ ∫ ω, W ω ∂μT := by
    rw [integral_sub (hint_sum S₀) ((hint_sum S₁).const_mul (2 / p)), integral_const_mul,
      hint_sum_eq S₀, hint_sum_eq S₁, hZ₀_exp]
    have h1 := mul_le_mul_of_nonneg_left
      (hZ₁_exp.trans (mul_le_mul_of_nonneg_right hS₁ (by positivity)))
      (by positivity : (0 : ℝ) ≤ 2 / p)
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ hp_pos.ne'] at h1
    dsimp only [S₀, target] at h1 ⊢
    nlinarith [hS₀, show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ T by positivity]
  by_contra hnone
  push Not at hnone
  have hpos : 0 < ∫ ω, (target - W ω) ∂μT :=
    (integral_pos_iff_support_of_nonneg (fun ω => sub_nonneg.mpr (hnone ω).le)
      ((integrable_const target).sub hintW)).mpr <| by
      simp [Function.support, fun ω => sub_ne_zero.mpr (hnone ω).ne']
  rw [integral_sub (integrable_const target) hintW, integral_const, probReal_univ, one_smul] at hpos
  linarith

/-- Converting a hyperplane witness into a dense subrectangle with `1`-density `< p / 2`. -/
private theorem subrectangle_of_hyperplane_witness {X Y ι : Type*} [Fintype X] [Fintype Y]
    [Fintype ι] [Nonempty X] [Nonempty Y] (f : X → Y → Bool) {X₁ : Finset X} {Y₁ : Finset Y}
    {uhat : X → EuclideanSpace ℝ ι} {vhat : Y → EuclideanSpace ℝ ι}
    {T : ℕ} {p : ℝ} (hp_pos : 0 < p) (ω : Fin T → EuclideanSpace ℝ ι)
    (hω : (1 / 32 : ℝ) * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * (1 / 4 : ℝ) ^ T ≤
      (∑ q ∈ (X₁ ×ˢ Y₁).filter fun q => f q.1 q.2 = false,
        (hyperplaneEvent uhat vhat q).indicator (fun _ => (1 : ℝ)) ω) -
      (2 / p) * (∑ q ∈ (X₁ ×ˢ Y₁).filter fun q => f q.1 q.2 = true,
        (hyperplaneEvent uhat vhat q).indicator (fun _ => (1 : ℝ)) ω)) :
    ∃ (A : Finset X) (B : Finset Y),
      A.Nonempty ∧ B.Nonempty ∧
      ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) ≤ (#A * #B : ℝ) * (2 : ℝ) ^ (2 * T + 5) ∧
      (#((A ×ˢ B).filter fun q => f q.1 q.2 = true) : ℝ) < (p / 2) * (#A * #B : ℝ) := by
  classical
  let A : Finset X := X₁.filter fun x => ∀ t : Fin T, 0 ≤ ⟪uhat x, ω t⟫
  let B : Finset Y := Y₁.filter fun y => ∀ t : Fin T, ⟪vhat y, ω t⟫ < 0
  have hZ_eq (b : Bool) :
      ∑ q ∈ (X₁ ×ˢ Y₁).filter (fun q => f q.1 q.2 = b),
          (hyperplaneEvent uhat vhat q).indicator (fun _ => (1 : ℝ)) ω =
        (#((A ×ˢ B).filter (fun q => f q.1 q.2 = b)) : ℝ) := by
    simp only [Set.indicator_apply, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext q
    simp only [Finset.mem_filter, Finset.mem_product, hyperplaneEvent, Set.mem_univ_pi,
      Set.mem_ofPred_eq, A, B, forall_and]
    tauto
  set target : ℝ := (1 / 32 : ℝ) * ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * (1 / 4 : ℝ) ^ T
  have hXY : (0 : ℝ) < (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) := by
    exact_mod_cast Nat.mul_pos Fintype.card_pos Fintype.card_pos
  have htarget_pos : 0 < target := by positivity
  have hW_val : target ≤ (#((A ×ˢ B).filter fun q => f q.1 q.2 = false) : ℝ) -
      (2 / p) * (#((A ×ˢ B).filter fun q => f q.1 q.2 = true) : ℝ) := by
    simpa only [hZ_eq false, hZ_eq true] using hω
  have hAB_sum : (#((A ×ˢ B).filter fun q => f q.1 q.2 = false) : ℝ) +
      (#((A ×ˢ B).filter fun q => f q.1 q.2 = true) : ℝ) = (#A : ℝ) * (#B : ℝ) := by
    exact_mod_cast card_filter_false_add_card_filter_true f A B
  have h2p_nn : 0 ≤ (2 / p) * (#((A ×ˢ B).filter fun q => f q.1 q.2 = true) : ℝ) := by positivity
  have hAB_nat : 0 < #A * #B := by exact_mod_cast (show (0 : ℝ) < (#A : ℝ) * #B by linarith)
  refine ⟨A, B, Finset.card_pos.mp (Nat.pos_of_mul_pos_right hAB_nat),
    Finset.card_pos.mp (Nat.pos_of_mul_pos_left hAB_nat), ?_, ?_⟩
  · exact (show ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) = target * (2 : ℝ) ^ (2 * T + 5) by
      rw [Nat.cast_mul]
      dsimp only [target]
      real_log) ▸ mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hlt : (2 / p) * (#((A ×ˢ B).filter fun q => f q.1 q.2 = true) : ℝ) < (#A : ℝ) * #B := by
      linarith
    rw [div_mul_eq_mul_div, div_lt_iff₀ hp_pos] at hlt
    linarith

/-- Single density-halving step via SVD, Markov truncation, orthogonal norm padding, and
`⌈3 π (ln 2) * 4 √(p * R)⌉` independent standard Gaussian hyperplanes [Lovett2016]. -/
theorem exists_subrectangle_density_halved {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] (f : X → Y → Bool) (R : ℕ) {p : ℝ}
    (hp : p = (#{q : X × Y | f q.1 q.2 = true} : ℝ) /
      ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)))
    (hR : (communicationMatrix ℝ f).rank ≤ R)
    (hp0 : 0 < (#{q : X × Y | f q.1 q.2 = true} : ℝ))
    (hp_half : p ≤ 1 / 2)
    (hL2 : 1 ≤ 4 * √(p * R)) :
    ∃ (A : Finset X) (B : Finset Y),
      A.Nonempty ∧ B.Nonempty ∧
      ((Fintype.card X * Fintype.card Y : ℕ) : ℝ) ≤
        (#A * #B : ℝ) *
          (2 : ℝ) ^ (2 * Nat.ceil (3 * Real.pi * Real.log 2 * (4 * √(p * R))) + 5) ∧
      (#((A ×ˢ B).filter fun q => f q.1 q.2 = true) : ℝ) < (p / 2) * (#A * #B : ℝ) := by
  classical
  have hxy_pos : (0 : ℝ) < (Fintype.card X : ℝ) * Fintype.card Y := by
    exact_mod_cast Nat.mul_pos Fintype.card_pos Fintype.card_pos
  have hp_pos : 0 < p := hp ▸ div_pos hp0 hxy_pos
  obtain ⟨emb⟩ := exists_balanced_embedding f R hp hR hp0
  obtain ⟨uhat, vhat, hu_norm, hv_norm, huv_inner⟩ := exists_unit_padded_vectors
    (lt_of_lt_of_le zero_lt_one hL2) emb.dot_eq emb.left_norm_le emb.right_norm_le
  have hS₁_le : (#((emb.rows ×ˢ emb.cols).filter fun q => f q.1 q.2 = true) : ℝ) ≤
      (#{q : X × Y | f q.1 q.2 = true} : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  have hS₀_ge : (1 / 16 : ℝ) * ((Fintype.card X : ℝ) * Fintype.card Y) ≤
      (#((emb.rows ×ˢ emb.cols).filter fun q => f q.1 q.2 = false) : ℝ) := by
    have hprod : (#((emb.rows ×ˢ emb.cols).filter fun q => f q.1 q.2 = false) : ℝ) +
        (#((emb.rows ×ˢ emb.cols).filter fun q => f q.1 q.2 = true) : ℝ) =
        (#emb.rows : ℝ) * (#emb.cols : ℝ) := by
      exact_mod_cast card_filter_false_add_card_filter_true f emb.rows emb.cols
    nlinarith [mul_le_mul emb.card_rows emb.card_cols (by positivity) (by positivity),
      (div_le_iff₀ hxy_pos).mp (hp ▸ hp_half)]
  obtain ⟨ω, hω⟩ := exists_hyperplane_witness f hp_pos hL2 hu_norm hv_norm huv_inner hS₀_ge
    (hS₁_le.trans_eq (by rw [hp, div_mul_cancel₀ _ hxy_pos.ne']))
  exact subrectangle_of_hyperplane_witness f hp_pos ω hω

end RealGaussianRounding

end Cslib.Communication
