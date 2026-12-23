/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import CslibFrontier.Foundations.Analysis.Normed.CoveringNumber
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Foundations.MeasureTheory.Integral.Lebesgue.Multiplicity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Euclidean ball-cap concentration and volume-packing bounds for sparse subsets

This module develops the geometric and combinatorial core for the Larsen–Nelson optimal nonlinear
Johnson–Lindenstrauss lower bound [LarsenNelson2017]:

1. **Euclidean ball-cap measure concentration (`addHaar_ball_cap_le`,
   `addHaar_translated_ball_cap_le`, `addHaar_translated_ball_cap_neg_lt_le`):**
   In any finite-dimensional real inner product space `E` with an additive Haar measure `μ`, the
   cap `{w ∈ Metric.ball 0 r | t ≤ ⟪u, w⟫}` (`‖u‖ ≤ M`) lies inside the shifted ball
   `Metric.ball ((t / ‖u‖ ^ 2) • u) √(r ^ 2 - (t / ‖u‖) ^ 2)`. Scaling by
   `Measure.addHaar_ball_mul_of_pos` and `1 - x ≤ exp (-x)` yields the sub-Gaussian tail bound
   `μ {w ∈ ball 0 r | t ≤ ⟪u, w⟫} ≤ exp (-dim E * t ^ 2 / (2 * M ^ 2 * r ^ 2)) * μ (ball 0 r)`
   without spherical coordinates or Gamma functions.
2. **Internal nets and isometric padding on `EuclideanSpace ℝ (Fin k)`:**
   `exists_closedBall_internalNet` specializes
   `Cslib.Metric.internalCoveringNumber_closedBall_toNat_le` to `EuclideanSpace ℝ (Fin k)`, and
   `padEuclidean` embeds `EuclideanSpace ℝ (Fin k)` isometrically into `EuclideanSpace ℝ (Fin k')`
   for `k ≤ k'`.
3. **Sparse-subset recovery and volume-packing core (`card_subsets_near_threshold_le`,
   `IsSeparatedSubset`, `card_isSeparatedSubset_le`):**
   Given `d₀` vectors `A : Fin d₀ → EuclideanSpace ℝ (Fin k)` of norm at most `M`, any family `ℱ`
   of `s`-subsets of `Fin d₀` whose indicator rows are separated (`⟪A i, v⟫ ≥ τ₁` for `i ∈ S`,
   `⟪A i, v⟫ ≤ τ₀` for `i ∉ S`) by witnesses `v` with `‖v‖ ≤ R` satisfies
   `#ℱ ≤ 2 * 2 ^ (s + s / 4) * exp (s / 4) * (4 * d₀ / s) ^ (s / 4) * ((R + r) / r) ^ k`
   whenever `r > 0` makes the ball-cap tail at margin `(τ₁ - τ₀) / 2` at most `s / (16 * d₀)`.

## Main definitions

* `Cslib.Probability.padEuclidean`: isometric zero-padding `EuclideanSpace ℝ (Fin k)` into
  `EuclideanSpace ℝ (Fin k')` for `k ≤ k'`.
* `Cslib.Probability.IsSeparatedSubset`: linear-threshold separability of a subset of rows of
  `A : Fin d₀ → EuclideanSpace ℝ (Fin k)` by a bounded vector `v`.

## Main results

* `Cslib.Probability.addHaar_ball_cap_le`,
  `Cslib.Probability.addHaar_translated_ball_cap_le`,
  `Cslib.Probability.addHaar_translated_ball_cap_neg_lt_le`: sub-Gaussian Haar-measure upper bounds
  for spherical caps in finite-dimensional real inner product spaces.
* `Cslib.Probability.exists_closedBall_internalNet`: internal `δ`-net of size at most
  `(1 + 2 * R / δ) ^ k` in `Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R`.
* `Cslib.Probability.norm_padEuclidean_sub`: `padEuclidean` preserves Euclidean distances.
* `Cslib.Probability.card_subsets_near_threshold_le`: combinatorial bound on `s`-subsets within
  symmetric-difference error `s / 4` of a fixed threshold set `T`.
* `Cslib.Probability.card_isSeparatedSubset_le`: Larsen–Nelson volume-packing upper bound on the
  number of linearly separated `s`-subsets [LarsenNelson2017].

## References

* [K. G. Larsen and J. Nelson, *Optimality of the Johnson–Lindenstrauss
  Lemma*][LarsenNelson2017].
-/

public section

namespace Cslib.Probability

open MeasureTheory Finset
open scoped BigOperators ENNReal RealInnerProductSpace

/-! ### Section 1: Euclidean ball-cap concentration via `Measure.addHaar_ball_mul_of_pos` -/

/-- **Sub-Gaussian Euclidean ball-cap concentration:** for any finite-dimensional real inner
product space `E`, additive Haar measure `μ`, `r > 0`, `M > 0`, `t ≥ 0`, and vector `u` with
`‖u‖ ≤ M`,
`μ {w ∈ Metric.ball 0 r | t ≤ ⟪u, w⟫} ≤ exp (-dim E * t ^ 2 / (2 * M ^ 2 * r ^ 2)) * μ (ball 0 r)`.
-/
theorem addHaar_ball_cap_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {r M t : ℝ} (hr : 0 < r) (hM : 0 < M) (ht : 0 ≤ t) {u : E} (hu : ‖u‖ ≤ M) :
    μ {w ∈ Metric.ball (0 : E) r | t ≤ ⟪u, w⟫} ≤
      ENNReal.ofReal (Real.exp (-(Module.finrank ℝ E : ℝ) * t ^ 2 / (2 * M ^ 2 * r ^ 2))) *
        μ (Metric.ball 0 r) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simpa using measure_mono (Set.sep_subset (Metric.ball (0 : E) r) _)
  by_cases htr : ‖u‖ * r ≤ t
  · have hempty : {w ∈ Metric.ball (0 : E) r | t ≤ ⟪u, w⟫} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun w ⟨hw, hinner⟩ => by
        have hwn : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw
        have hle := real_inner_le_norm u w
        rcases (norm_nonneg u).eq_or_lt with hu0 | hu_pos
        · rw [← hu0, zero_mul] at hle
          linarith only [hle, hinner, ht_pos]
        · linarith only [hle, mul_lt_mul_of_pos_left hwn hu_pos, htr, hinner]
    rw [hempty, measure_empty]
    exact zero_le
  push Not at htr
  have hu_pos : 0 < ‖u‖ := pos_of_mul_pos_left (ht_pos.trans htr) hr.le
  set s : ℝ := t / ‖u‖
  have hs_lt : s < r := (div_lt_iff₀ hu_pos).mpr (by linarith only [htr])
  have hrad : 0 < r ^ 2 - s ^ 2 :=
    sub_pos.mpr (sq_lt_sq' (by linarith only [div_nonneg ht_pos.le hu_pos.le, hs_lt]) hs_lt)
  set ρ : ℝ := Real.sqrt (r ^ 2 - s ^ 2)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hrad
  have hsub : {w ∈ Metric.ball (0 : E) r | t ≤ ⟪u, w⟫} ⊆ Metric.ball ((t / ‖u‖ ^ 2) • u) ρ := by
    intro w ⟨hw, hinner⟩
    have hwn : ‖w‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hw
    rw [Metric.mem_ball, dist_eq_norm]
    refine lt_of_pow_lt_pow_left₀ 2 hρ_pos.le ?_
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm u w, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.sq_sqrt hrad.le]
    have hc : (t / ‖u‖ ^ 2 * ‖u‖) ^ 2 = s ^ 2 := by
      simp only [s]
      field_simp
    have hterm : s ^ 2 ≤ t / ‖u‖ ^ 2 * ⟪u, w⟫ :=
      (show s ^ 2 = t / ‖u‖ ^ 2 * t by
        simp only [s]
        ring).trans_le (mul_le_mul_of_nonneg_left hinner (by positivity))
    linarith only [hc, hterm, sq_lt_sq' (by linarith only [norm_nonneg w, hwn]) hwn]
  have hbase : ρ / r ≤ Real.exp (-(t ^ 2 / (2 * M ^ 2 * r ^ 2))) := by
    refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
    rw [div_pow, Real.sq_sqrt hrad.le, ← Real.exp_natCast_mul, sub_div, div_self (by positivity)]
    have h1 : t ^ 2 / (M ^ 2 * r ^ 2) ≤ s ^ 2 / r ^ 2 := by
      have _ := hM
      rw [div_pow, div_div]
      gcongr
    refine (show 1 - s ^ 2 / r ^ 2 ≤ -(t ^ 2 / (M ^ 2 * r ^ 2)) + 1 by linarith).trans ?_
    refine (Real.add_one_le_exp _).trans_eq ?_
    congr 1
    push_cast
    ring
  calc μ {w ∈ Metric.ball (0 : E) r | t ≤ ⟪u, w⟫}
      ≤ μ (Metric.ball ((t / ‖u‖ ^ 2) • u) ρ) := measure_mono hsub
    _ = ENNReal.ofReal ((ρ / r) ^ Module.finrank ℝ E) * μ (Metric.ball 0 r) := by
        conv_lhs => rw [show ρ = (ρ / r) * r by field_simp]
        exact μ.addHaar_ball_mul_of_pos _ (by positivity) r
    _ ≤ ENNReal.ofReal (Real.exp (-(Module.finrank ℝ E : ℝ) * t ^ 2 / (2 * M ^ 2 * r ^ 2))) *
          μ (Metric.ball 0 r) := by
        refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
        refine (pow_le_pow_left₀ (by positivity) hbase _).trans_eq ?_
        rw [← Real.exp_natCast_mul]
        congr 1
        ring

/-- Translated upper-tail Euclidean ball-cap bound around an arbitrary center `v : E`. -/
theorem addHaar_translated_ball_cap_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (v : E) {r M t : ℝ} (hr : 0 < r) (hM : 0 < M) (ht : 0 ≤ t) {u : E} (hu : ‖u‖ ≤ M) :
    μ {z ∈ Metric.ball v r | t ≤ ⟪u, z - v⟫} ≤
      ENNReal.ofReal (Real.exp (-(Module.finrank ℝ E : ℝ) * t ^ 2 / (2 * M ^ 2 * r ^ 2))) *
        μ (Metric.ball 0 r) := by
  have hpre : {z ∈ Metric.ball v r | t ≤ ⟪u, z - v⟫} =
      (fun z => -v + z) ⁻¹' {w ∈ Metric.ball (0 : E) r | t ≤ ⟪u, w⟫} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_ball, dist_eq_norm, sub_zero,
      neg_add_eq_sub]
  rw [hpre, measure_preimage_add]
  exact addHaar_ball_cap_le μ hr hM ht hu

/-- Translated strict lower-tail Euclidean ball-cap bound around an arbitrary center `v : E`. -/
theorem addHaar_translated_ball_cap_neg_lt_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (v : E) {r M t : ℝ} (hr : 0 < r) (hM : 0 < M) (ht : 0 ≤ t) {u : E} (hu : ‖u‖ ≤ M) :
    μ {z ∈ Metric.ball v r | ⟪u, z - v⟫ < -t} ≤
      ENNReal.ofReal (Real.exp (-(Module.finrank ℝ E : ℝ) * t ^ 2 / (2 * M ^ 2 * r ^ 2))) *
        μ (Metric.ball 0 r) := by
  have hsub : {z ∈ Metric.ball v r | ⟪u, z - v⟫ < -t} ⊆
      {z ∈ Metric.ball v r | t ≤ ⟪-u, z - v⟫} := fun z ⟨hz, hlt⟩ =>
    ⟨hz, by rw [inner_neg_left]; linarith⟩
  have hnorm : ‖-u‖ ≤ M := by simpa only [norm_neg] using hu
  exact (measure_mono hsub).trans (addHaar_translated_ball_cap_le μ v hr hM ht hnorm)

/-! ### Section 2: Internal nets and isometric padding on `EuclideanSpace ℝ (Fin k)` -/

/-- Every closed ball of radius `R ≥ 0` in `EuclideanSpace ℝ (Fin k)` admits an internal `δ`-net
of size at most `(1 + 2 * R / δ) ^ k` (`0 < δ`), reusing `Cslib.Metric` volumetric bounds. -/
theorem exists_closedBall_internalNet (k : ℕ) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin k)),
      (T.card : ℝ) ≤ (1 + 2 * R / δ) ^ k ∧
      (∀ y ∈ T, ‖y‖ ≤ R) ∧
      ∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ ≤ R → ∃ y ∈ T, ‖x - y‖ ≤ δ := by
  have hlt : Cslib.Metric.internalCoveringNumber
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) R) δ < ⊤ :=
    (Cslib.Metric.internalCoveringNumber_le_packingNumber _ hδ.le).trans_lt
      (Cslib.Metric.packingNumber_closedBall_lt_top (0 : EuclideanSpace ℝ (Fin k)) hR hδ)
  obtain ⟨T, hTcard, hTs, hTcov⟩ := Cslib.Metric.exists_internalCover_of_lt_top hlt
  have hbound := Cslib.Metric.internalCoveringNumber_closedBall_toNat_le
    (0 : EuclideanSpace ℝ (Fin k)) hR hδ
  rw [finrank_euclideanSpace_fin, ← hTcard, ENat.toNat_natCast] at hbound
  refine ⟨T, hbound, fun y hy => ?_, fun x hx => ?_⟩
  · simpa [Metric.mem_closedBall, dist_zero_right] using hTs y hy
  · obtain ⟨y, hy, hxy⟩ := hTcov x (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
    exact ⟨y, hy, by simpa [dist_eq_norm] using hxy⟩

/-- Isometric zero-padding embedding `EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k')`
for `k ≤ k'`. -/
def padEuclidean {k : ℕ} (k' : ℕ) (x : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k') :=
  WithLp.toLp 2 fun j : Fin k' => if hj : j.val < k then x ⟨j.val, hj⟩ else 0

/-- `padEuclidean` preserves Euclidean distances exactly whenever `k ≤ k'`. -/
theorem norm_padEuclidean_sub {k k' : ℕ} (h : k ≤ k') (x y : EuclideanSpace ℝ (Fin k)) :
    ‖padEuclidean k' x - padEuclidean k' y‖ = ‖x - y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb h))), Finset.sum_map]
  · exact Finset.sum_congr rfl fun i _ => by simp [padEuclidean, i.isLt]
  · intro j _ hj
    have hnot : ¬ j.val < k := fun hlt =>
      hj (Finset.mem_map.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [padEuclidean, hnot]

/-! ### Section 3: Sparse-subset recovery and volume-packing core -/

/-- For a fixed threshold set `T : Finset (Fin d₀)` and sparsity `s`, the number of `s`-subsets `S`
with `#(S \ T) ≤ s / 4` and `#(T \ S) ≤ s / 4` is at most
`2 ^ (s + s / 4) * ∑ j ∈ range (s / 4 + 1), d₀.choose j`. -/
theorem card_subsets_near_threshold_le {d₀ s : ℕ} (T : Finset (Fin d₀)) :
    #((Finset.powersetCard s (Finset.univ : Finset (Fin d₀))).filter fun S =>
        #(S \ T) ≤ s / 4 ∧ #(T \ S) ≤ s / 4) ≤
      2 ^ (s + s / 4) * ∑ j ∈ Finset.range (s / 4 + 1), d₀.choose j := by
  classical
  set 𝒜 := (Finset.powersetCard s (Finset.univ : Finset (Fin d₀))).filter fun S =>
    #(S \ T) ≤ s / 4 ∧ #(T \ S) ≤ s / 4
  rcases 𝒜.eq_empty_or_nonempty with h𝒜 | ⟨S₀, hS₀⟩
  · simp [h𝒜]
  have hS₀_mem := Finset.mem_filter.mp hS₀
  have hS₀_card : #S₀ = s := (Finset.mem_powersetCard.mp hS₀_mem.1).2
  have hT_card : #T ≤ s + s / 4 := by
    have := Finset.card_le_card_sdiff_add_card (s := T) (t := S₀)
    omega
  let ℬ : Finset (Finset (Fin d₀)) :=
    (Finset.range (s / 4 + 1)).biUnion fun j => Finset.powersetCard j Finset.univ
  have hℬ_card : #ℬ = ∑ j ∈ Finset.range (s / 4 + 1), d₀.choose j := by
    rw [Finset.card_biUnion fun _ _ _ _ hij => Finset.disjoint_left.mpr fun _ hi hj =>
      hij ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj).2)]
    simp
  have hle : #𝒜 ≤ #(T.powerset ×ˢ ℬ) :=
    Finset.card_le_card_of_injOn (fun S => (S ∩ T, S \ T))
      (fun S hS => Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        Finset.mem_biUnion.mpr ⟨#(S \ T),
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hS).2.1),
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩⟩)
      fun S₁ _ S₂ _ h => by
        rw [← Finset.sdiff_union_inter S₁ T, ← Finset.sdiff_union_inter S₂ T,
          (Prod.mk.inj h).1, (Prod.mk.inj h).2]
  calc #𝒜 ≤ #(T.powerset ×ˢ ℬ) := hle
    _ = 2 ^ #T * ∑ j ∈ Finset.range (s / 4 + 1), d₀.choose j := by
        rw [Finset.card_product, Finset.card_powerset, hℬ_card]
    _ ≤ 2 ^ (s + s / 4) * ∑ j ∈ Finset.range (s / 4 + 1), d₀.choose j :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hT_card)

/-- A subset `S : Finset (Fin d₀)` is `(A, R, τ₁, τ₀)`-separated in `EuclideanSpace ℝ (Fin k)`
when some witness `v` of norm at most `R` satisfies `⟪A i, v⟫ ≥ τ₁` for all `i ∈ S` and
`⟪A i, v⟫ ≤ τ₀` for all `i ∉ S`. -/
@[expose] def IsSeparatedSubset {d₀ k : ℕ} (A : Fin d₀ → EuclideanSpace ℝ (Fin k))
    (R τ₁ τ₀ : ℝ) (S : Finset (Fin d₀)) : Prop :=
  ∃ v : EuclideanSpace ℝ (Fin k), ‖v‖ ≤ R ∧
    (∀ i ∈ S, τ₁ ≤ ⟪A i, v⟫) ∧ (∀ i ∉ S, ⟪A i, v⟫ ≤ τ₀)

/-- **Larsen–Nelson volume-packing bound for linearly separated `s`-subsets** [LarsenNelson2017]:
given `d₀` vectors `A : Fin d₀ → EuclideanSpace ℝ (Fin k)` (`1 ≤ s ≤ d₀`) with `M > 0` and
`‖A i‖ ≤ M`, if `r > 0` makes the ball-cap tail at margin `η = (τ₁ - τ₀) / 2` at most
`s / (16 * d₀)`, then every family `ℱ` of `s`-subsets that are `(A, R, τ₁, τ₀)`-separated satisfies
`#ℱ ≤ 2 * 2 ^ (s + s / 4) * exp (s / 4) * (4 * d₀ / s) ^ (s / 4) * ((R + r) / r) ^ k`. -/
theorem card_isSeparatedSubset_le {d₀ k s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d₀)
    (A : Fin d₀ → EuclideanSpace ℝ (Fin k)) {M R τ₁ τ₀ r : ℝ} (hM : 0 < M)
    (hA : ∀ i, ‖A i‖ ≤ M) (hR : 0 ≤ R) (hτ : τ₀ < τ₁) (hr : 0 < r)
    (htail : Real.exp (-(k : ℝ) * ((τ₁ - τ₀) / 2) ^ 2 / (2 * M ^ 2 * r ^ 2)) ≤
      (s : ℝ) / (16 * d₀))
    {ℱ : Finset (Finset (Fin d₀))}
    (hℱ : ∀ S ∈ ℱ, S.card = s ∧ IsSeparatedSubset A R τ₁ τ₀ S) :
    (ℱ.card : ℝ) ≤
      2 * (2 : ℝ) ^ (s + s / 4) * Real.exp ((s : ℝ) / 4) *
        (4 * (d₀ : ℝ) / s) ^ (s / 4) * ((R + r) / r) ^ k := by
  classical
  let E := EuclideanSpace ℝ (Fin k)
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  set η : ℝ := (τ₁ - τ₀) / 2 with hη_def
  set τ : ℝ := (τ₁ + τ₀) / 2 with hτ_def
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hd_pos : (0 : ℝ) < d₀ := hs_pos.trans_le (Nat.cast_le.mpr hsd)
  rw [← finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k)] at htail
  choose! v hv_norm hv_in hv_out using fun S (hS : S ∈ ℱ) => (hℱ S hS).2
  let badSet (S : Finset (Fin d₀)) (i : Fin d₀) : Set E :=
    {z ∈ Metric.ball (v S) r | η ≤ ⟪if i ∈ S then -A i else A i, z - v S⟫}
  have hbadSet_meas (S : Finset (Fin d₀)) (i : Fin d₀) : MeasurableSet (badSet S i) :=
    Metric.isOpen_ball.measurableSet.inter (isClosed_le (f := fun _ : E => η)
      (g := fun z : E => ⟪if i ∈ S then -A i else A i, z - v S⟫) continuous_const
      (continuous_const.inner (continuous_id.sub continuous_const))).measurableSet
  let bad (S : Finset (Fin d₀)) : Set E :=
    {z | ((s / 4 + 1 : ℕ) : ℝ≥0∞) ≤ #{i ∈ Finset.univ | z ∈ badSet S i}}
  let G (S : Finset (Fin d₀)) : Set E := Metric.ball (v S) r \ bad S
  -- Markov over all `d₀` coordinates gives `2 * μ (bad S) ≤ μ (ball 0 r)`,
  -- hence `μ (ball 0 r) ≤ 2 * μ (G S)`.
  have hG_meas_ge (S : Finset (Fin d₀)) : μ (Metric.ball (0 : E) r) ≤ 2 * μ (G S) := by
    have hbad_le : 2 * μ (bad S) ≤ μ (Metric.ball 0 r) := by
      refine (ENNReal.mul_le_mul_iff_right (a := ((s / 4 + 1 : ℕ) : ℝ≥0∞))
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) (ENNReal.natCast_ne_top _)).mp ?_
      rw [mul_left_comm]
      refine (mul_le_mul_of_nonneg_left ((mul_meas_ge_le_lintegral
        (measurable_card_filter_mem fun i _ => hbadSet_meas S i) _).trans_eq
        (lintegral_card_filter_mem μ fun i _ => hbadSet_meas S i) |>.trans
        (Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ =>
          (addHaar_translated_ball_cap_le μ (v S) hr hM (by linarith)
            (by split_ifs <;> simpa using hA i)).trans
            (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal htail) zero_le)))
        zero_le).trans ?_
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_right_comm, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (by omega : 2 * s ≤ (s / 4 + 1) * 16)) hd_pos.le
    refine ENNReal.le_of_add_le_add_right
      (measure_ball_lt_top (μ := μ) (x := (0 : E)) (r := r)).ne ?_
    calc μ (Metric.ball 0 r) + μ (Metric.ball 0 r)
        = 2 * μ (Metric.ball (v S) r) :=
          (two_mul _).symm.trans (by rw [μ.addHaar_ball_center (v S) r])
      _ ≤ 2 * (μ (G S) + μ (bad S)) := mul_le_mul_of_nonneg_left
          ((measure_mono (Set.subset_sdiff_union _ _)).trans (measure_union_le _ _)) zero_le
      _ ≤ 2 * μ (G S) + μ (Metric.ball 0 r) := (mul_add _ _ _).trans_le (add_le_add le_rfl hbad_le)
  -- Pointwise multiplicity bound: every `z ∈ E` lies in at most `D_max` sets `G S` (`S ∈ ℱ`),
  -- and every `G S` lies in `Metric.ball 0 (R + r)`.
  set D_max : ℕ := 2 ^ (s + s / 4) * ∑ j ∈ Finset.range (s / 4 + 1), d₀.choose j
  have hmult (z : E) : #{S ∈ ℱ | z ∈ G S} ≤ D_max := by
    let T : Finset (Fin d₀) := Finset.univ.filter fun i => τ ≤ ⟪A i, z⟫
    refine (Finset.card_le_card fun S hS => ?_).trans (card_subsets_near_threshold_le T)
    obtain ⟨hSℱ, hzB, hzNotBad⟩ := Finset.mem_filter.mp hS
    have hm : #{i ∈ Finset.univ | z ∈ badSet S i} ≤ s / 4 :=
      Nat.lt_succ_iff.mp (not_le.mp fun h => hzNotBad (Set.mem_ofPred_eq.mpr (Nat.cast_le.mpr h)))
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (hℱ S hSℱ).1⟩,
      (Finset.card_le_card fun i hi => ?_).trans hm, (Finset.card_le_card fun i hi => ?_).trans hm⟩
    · obtain ⟨hiS, hiT⟩ := Finset.mem_sdiff.mp hi
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, badSet, hiS, ↓reduceIte] at hiT ⊢
      exact ⟨hzB, by
        rw [inner_neg_left, inner_sub_right]
        linarith only [hiT, hv_in S hSℱ i hiS, hη_def, hτ_def]⟩
    · obtain ⟨hiT, hiS⟩ := Finset.mem_sdiff.mp hi
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, badSet, hiS, ↓reduceIte] at hiT ⊢
      exact ⟨hzB, by
        rw [inner_sub_right]
        linarith only [hiT, hv_out S hSℱ i hiS, hη_def, hτ_def]⟩
  -- Double-count over `E`, cancel `μ (ball 0 r)`, and bound `D_max`.
  have hcancel := (ENNReal.mul_le_mul_iff_left
    (IsOpen.measure_pos μ Metric.isOpen_ball ⟨0, Metric.mem_ball_self hr⟩).ne'
    measure_ball_lt_top.ne).mp <|
    calc (ℱ.card : ℝ≥0∞) * μ (Metric.ball 0 r)
        ≤ 2 * ∑ S ∈ ℱ, μ (G S) := by
          rw [← nsmul_eq_mul, Finset.mul_sum]
          exact Finset.card_nsmul_le_sum _ _ _ fun S _ => hG_meas_ge S
      _ ≤ 2 * ((D_max : ℝ≥0∞) * μ (Metric.ball 0 (R + r))) :=
            mul_le_mul_of_nonneg_left (sum_measure_le_mul_measure_of_card_le μ (B := G)
              (fun S _ => Metric.isOpen_ball.measurableSet.diff
                (measurable_card_filter_mem (fun i _ => hbadSet_meas S i) measurableSet_Ici))
              (fun S hSℱ z hzG => Metric.mem_ball.mpr (by
                linarith only [Metric.mem_ball.mp hzG.1,
                  (dist_zero_right (v S)).trans_le (hv_norm S hSℱ), dist_triangle z (v S) 0]))
              fun z _ => hmult z) zero_le
      _ = ENNReal.ofReal (2 * (D_max : ℝ) * ((R + r) / r) ^ k) * μ (Metric.ball 0 r) := by
            conv_lhs => rw [show R + r = ((R + r) / r) * r by field_simp]
            rw [μ.addHaar_ball_mul_of_pos 0 (div_pos (add_pos_of_nonneg_of_pos hR hr) hr),
              finrank_euclideanSpace_fin, ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast,
              mul_assoc, mul_assoc]
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcancel
  have hchoose := Cslib.sum_choose_le_exp_mul_pow d₀ (s / 4) (4 * (d₀ : ℝ) / s)
    ((le_div_iff₀ hs_pos).mpr (by linarith [Nat.cast_le (α := ℝ).mpr hsd]))
  rw [show (d₀ : ℝ) / (4 * (d₀ : ℝ) / s) = (s : ℝ) / 4 by field_simp] at hchoose
  calc (ℱ.card : ℝ) ≤ 2 * (D_max : ℝ) * ((R + r) / r) ^ k := hcancel
    _ ≤ 2 * ((2 : ℝ) ^ (s + s / 4) *
          (Real.exp ((s : ℝ) / 4) * (4 * (d₀ : ℝ) / s) ^ (s / 4))) * ((R + r) / r) ^ k := by
        simp only [D_max, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum]
        gcongr
    _ = _ := by ring

end Cslib.Probability
