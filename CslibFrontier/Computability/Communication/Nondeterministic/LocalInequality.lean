/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Computability.Communication.Nondeterministic.PartitionCover
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Local bounds for unambiguous communication of inequality

In a partition of the off-diagonal entries of an `m × m` matrix into rectangles, let
`A i` and `B j` be the sets of rectangles containing row `i` and column `j`, respectively.
Then `#(A i ∩ B j)` is zero on the diagonal and one everywhere else. Conversely, any
such **1-cross intersecting** set pair system gives a partition, one rectangle per witness.

Write `a` and `b` for upper bounds on the sizes of these two sets. They measure the local
cost to each party. King, Magnan and Palmer proved `log m ≤ √(a b)`
[KingMagnanPalmer2026, Theorem 1, p. 2]. Here we prove the stronger bound

`log m ≤ (4/3) log 2 √(a b)`.

For equal budgets `a = b = n`, the order satisfies `m³ ≤ 2^(4n)`. This gives the base
`2^(4/3) < 2.52 < e`, answering [KingMagnanPalmer2026, Problem 6, p. 5] affirmatively.

## Proof idea

Give the inputs nonnegative masses `p i`, with total `M`, and put `q i = √(p i)`.
For a rectangle `L × R` put `x = √(p(L) p(R))`. For each scale `t > 0` choose a threshold
uniformly between `t/2` and `2t`. Project onto the span of `q` and the vectors `q|L` of
rectangles meeting that threshold. Only finitely many projections occur.

Let `Q` be the average projection. The sum of `2 qᵢ qⱼ Qᵢⱼ / t - Qᵢⱼ²` is `2M/t - ‖Q‖_F²`.
Nested projections multiply to the smaller projection. Thus the squared norm counts the
expected rank at the larger of two independent thresholds. A rectangle included with
probability `c` costs at most `c²` dimensions in this estimate. Its inner product
`⟪Q(q|L), q|R⟫` is at most `(1-c)x/2` by disjointness and reflection. Completing the
square and integrating gives `(8/3) log 2 · x - x²/M` per rectangle. The quadratic terms
cancel against the diagonal by exact partitioning. This gives the entropy inequality
and then a Kraft inequality with reciprocal witness prices.

## Main results

The following are original results.

* `IsPartitionCover.entropy_le_of_ne`: a weighted lower bound on the sum of the geometric
  means of rectangle side masses.
* `sum_exp_le_one_of_one_cross`: a Kraft inequality with reciprocal costs per witness.
* `card_le_exp_of_one_cross`: the asymmetric bound for arbitrary finite sets of witnesses
  on each input, even in an infinite ambient type.
* `IsPartitionCover.card_le_pow_of_ne_submatrix`: the local bound on the order of any
  forced inequality submatrix of a relation.

## References

* [D. King, V. Magnan and C. Palmer, *1-cross intersecting set pair systems are small*]
  [KingMagnanPalmer2026], arXiv:2609.23891v1, Theorem 1 and Problem 6.
-/

public section

namespace Cslib.Communication.Nondeterministic

open Finset Real
open scoped InnerProductSpace

variable {X κ : Type*} [Fintype X]

/-! ### Integrals of the diagonal and rectangle costs -/

open Set (EqOn notMem_uIcc_of_lt uIoo uIoo_of_le)
open intervalIntegral

private noncomputable def diagonalCost (p t : ℝ) : ℝ :=
  if t < p then 1 else 2 * (p / t) - (p / t) ^ 2

private noncomputable def charge (x t : ℝ) : ℝ :=
  min 1 (max 0 ((2 * (x / t) - 1) / 3))

private noncomputable def rectangleCost (x t : ℝ) : ℝ :=
  if 2 * t < x then 1
  else if t < 2 * x then (4 * (x / t) - 1 - (x / t) ^ 2) / 3 else (x / t) ^ 2

private theorem integral_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    IntervalIntegrable (fun t => c / t) MeasureTheory.volume a b ∧
      (∫ t in a..b, c / t) = c * Real.log (b / a) := by
  have hn := notMem_uIcc_of_lt ha hb
  refine ⟨(continuousOn_const.div continuousOn_id
    (fun _ h => ne_of_mem_of_not_mem h hn)).intervalIntegrable, ?_⟩
  rw [← integral_inv_of_pos ha hb, ← intervalIntegral.integral_const_mul]
  simp [div_eq_mul_inv]

private theorem integral_ratio_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    IntervalIntegrable (fun t => (c / t) ^ 2) MeasureTheory.volume a b ∧
      (∫ t in a..b, (c / t) ^ 2) = c ^ 2 / a - c ^ 2 / b := by
  have hn := notMem_uIcc_of_lt ha hb
  refine ⟨((continuousOn_const.div continuousOn_id
    (fun _ h => ne_of_mem_of_not_mem h hn)).pow 2).intervalIntegrable, ?_⟩
  have h := integral_zpow (n := -2) (Or.inr ⟨by norm_num, hn⟩)
  norm_num [zpow_neg] at h
  simp_rw [div_pow, div_eq_mul_inv, intervalIntegral.integral_const_mul, h]
  ring

private theorem integral_diagonalCost {p M : ℝ} (hp : 0 ≤ p) (hle : p ≤ M) :
    IntervalIntegrable (diagonalCost p) MeasureTheory.volume 0 M ∧
      (∫ t in (0 : ℝ)..M, diagonalCost p t) =
        2 * p * (Real.log M - Real.log p) + p ^ 2 / M := by
  rcases hp.eq_or_lt with rfl | hp
  · have h : EqOn (diagonalCost 0) (fun _ => 0) (uIoo 0 M) := by
      rw [uIoo_of_le hle]
      exact fun t ht => by simp [diagonalCost, ht.1.not_gt]
    rw [intervalIntegrable_congr_uIoo h, integral_congr_uIoo h]
    simp
  have hM := hp.trans_le hle
  obtain ⟨hi, hi'⟩ := integral_ratio hp hM p
  obtain ⟨hs, hs'⟩ := integral_ratio_sq hp hM p
  have h₁ : EqOn (diagonalCost p) (fun _ => 1) (uIoo 0 p) := by
    rw [uIoo_of_le hp.le]
    exact fun _ ht => ite_eq_left ht.2
  have h₂ : EqOn (diagonalCost p) (fun t => 2 * (p / t) - (p / t) ^ 2) (uIoo p M) := by
    rw [uIoo_of_le hle]
    exact fun _ ht => ite_eq_right ht.1.not_gt
  have hleft := intervalIntegrable_const.congr_uIoo (μ := MeasureTheory.volume) h₁.symm
  have hright := ((hi.const_mul 2).sub hs).congr_uIoo h₂.symm
  refine ⟨hleft.trans hright, ?_⟩
  rw [← integral_add_adjacent_intervals hleft hright, integral_congr_uIoo h₁,
    integral_congr_uIoo h₂, intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_sub (hi.const_mul 2) hs,
    intervalIntegral.integral_const_mul, hi', hs', Real.log_div hM.ne' hp.ne']
  field_simp
  ring

private theorem integral_rectangleCost {x M : ℝ} (hx : 0 ≤ x) (hle : 2 * x ≤ M) :
    IntervalIntegrable (rectangleCost x) MeasureTheory.volume 0 M ∧
      (∫ t in (0 : ℝ)..M, rectangleCost x t) =
        (8 / 3 * Real.log 2) * x - x ^ 2 / M := by
  rcases hx.eq_or_lt with rfl | hx
  · have h : EqOn (rectangleCost 0) (fun _ => 0) (uIoo 0 M) := by
      rw [uIoo_of_le (by simpa using hle)]
      intro t ht
      simp [rectangleCost, ht.1.not_gt, (mul_pos two_pos ht.1).not_gt]
    rw [intervalIntegrable_congr_uIoo h, integral_congr_uIoo h]
    simp
  have ha : 0 < x / 2 := by positivity
  have hb : 0 < 2 * x := by positivity
  obtain ⟨hi, hi'⟩ := integral_ratio ha hb x
  obtain ⟨hs, hs'⟩ := integral_ratio_sq ha hb x
  obtain ⟨hr, hr'⟩ := integral_ratio_sq hb (hb.trans_le hle) x
  have h₁ : EqOn (rectangleCost x) (fun _ => 1) (uIoo 0 (x / 2)) := by
    rw [uIoo_of_le ha.le]
    exact fun _ ht => ite_eq_left (by linarith [ht.2])
  have h₂ : EqOn (rectangleCost x) (fun t => (4 * (x / t) - 1 - (x / t) ^ 2) / 3)
      (uIoo (x / 2) (2 * x)) := by
    rw [uIoo_of_le (by linarith : x / 2 ≤ 2 * x)]
    intro t ht
    rw [rectangleCost, ite_eq_right (by linarith [ht.1]), ite_eq_left ht.2]
  have h₃ : EqOn (rectangleCost x) (fun t => (x / t) ^ 2) (uIoo (2 * x) M) := by
    rw [uIoo_of_le hle]
    intro t ht
    rw [rectangleCost, ite_eq_right (by linarith [ht.1]), ite_eq_right ht.1.not_gt]
  have hleft := intervalIntegrable_const.congr_uIoo (μ := MeasureTheory.volume) h₁.symm
  have hlin := (hi.const_mul 4).sub (intervalIntegrable_const (c := (1 : ℝ)))
  have hmid := ((hlin.sub hs).div_const 3).congr_uIoo h₂.symm
  have hright := hr.congr_uIoo h₃.symm
  have hratio : 2 * x / (x / 2) = 2 ^ 2 := by field_simp
  refine ⟨(hleft.trans hmid).trans hright, ?_⟩
  rw [← integral_add_adjacent_intervals (hleft.trans hmid) hright,
    ← integral_add_adjacent_intervals hleft hmid, integral_congr_uIoo h₁,
    integral_congr_uIoo h₂, integral_congr_uIoo h₃, intervalIntegral.integral_const,
    smul_eq_mul, intervalIntegral.integral_div, intervalIntegral.integral_sub hlin hs,
    intervalIntegral.integral_sub (hi.const_mul 4) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul, hi', hs', hr', hratio, Real.log_pow]
  push_cast
  field_simp
  ring

/-! ### A projection at a single scale -/

private noncomputable def massVector (p : X → ℝ) (s : Finset X) : EuclideanSpace ℝ X :=
  ∑ i ∈ s, √(p i) • EuclideanSpace.basisFun X ℝ i

private theorem norm_massVector {p : X → ℝ} (hp : ∀ i, 0 ≤ p i) (s : Finset X) :
    ‖massVector p s‖ = √(∑ i ∈ s, p i) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, massVector,
    (EuclideanSpace.basisFun X ℝ).orthonormal.inner_sum]
  simp [Real.mul_self_sqrt (hp _)]

private theorem inner_massVector_disjoint {s u : Finset X} (h : Disjoint s u) (p : X → ℝ) :
    ⟪massVector p s, massVector p u⟫_ℝ = 0 := by
  classical
  simp only [massVector, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun X ℝ).orthonormal]
  exact sum_eq_zero fun i hi => by simp [disjoint_left.mp h.symm hi]

private noncomputable def entry (U : Submodule ℝ (EuclideanSpace ℝ X)) (i j : X) : ℝ :=
  ⟪U.starProjection (EuclideanSpace.basisFun X ℝ i), EuclideanSpace.basisFun X ℝ j⟫_ℝ

private theorem weighted_entry_sum (U : Submodule ℝ (EuclideanSpace ℝ X))
    (p : X → ℝ) (s u : Finset X) :
    ∑ i ∈ s, ∑ j ∈ u, (√(p i) * √(p j)) * entry U i j =
      ⟪U.starProjection (massVector p s), massVector p u⟫_ℝ := by
  rw [sum_comm]
  simp only [massVector, map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, entry, mul_assoc, mul_left_comm]

private theorem sum_sq_entry (U : Submodule ℝ (EuclideanSpace ℝ X)) :
    ∑ i, ∑ j, (entry U i j) ^ 2 = (Module.finrank ℝ U : ℝ) := by
  have h : LinearMap.IsProj U U.starProjection.toLinearMap :=
    ⟨U.starProjection_apply_mem, fun _ hx => Submodule.starProjection_eq_self_iff.mpr hx⟩
  rw [← h.trace, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun X ℝ)]
  refine sum_congr rfl fun i _ => ?_
  simp only [entry, OrthonormalBasis.sum_sq_inner_left, ContinuousLinearMap.coe_coe]
  rw [real_inner_comm]
  exact (U.re_inner_starProjection_eq_normSq _).symm

-- Reflecting in U bounds every off-diagonal compression of the projection.
private theorem twice_inner_projection_le (U : Submodule ℝ (EuclideanSpace ℝ X))
    (v w : EuclideanSpace ℝ X) :
    2 * ⟪U.starProjection v, w⟫_ℝ - ⟪v, w⟫_ℝ ≤ ‖v‖ * ‖w‖ := by
  have h := real_inner_le_norm (U.reflection v) w
  rw [LinearIsometryEquiv.norm_map, Submodule.reflection_apply, inner_sub_left, two_smul,
    inner_add_left, ← two_mul] at h
  exact h

/-! ### Finite threshold distributions -/

-- Put the length of each consecutive interval at its right endpoint.
private theorem threshold_weights (S : Finset ℝ) (hs : ∀ a ∈ S, 0 ≤ a) :
    ∃ p : ℝ → ℝ, (∀ a ∈ S, 0 ≤ p a) ∧
      (∀ a ∈ S, ∑ r ∈ S, (if r ≤ a then p r else 0) = a) ∧
      ∀ b, 0 ≤ b → (∀ a ∈ S, a ≤ b) → ∑ a ∈ S, p a ≤ b := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0, by simp, by simp, fun _ hb _ => by simpa⟩
  | insert a S ha ih =>
    have has : a ∉ S := fun h => lt_irrefl _ (ha a h)
    obtain ⟨p, hp, he, hu⟩ := ih fun b hb => hs b (mem_insert_of_mem hb)
    let q := Function.update p a (a - ∑ r ∈ S, p r)
    have hq (x : ℝ) (hx : x ∈ S) : q x = p x := Function.update_of_ne (ha x hx).ne ..
    have heq : ∑ r ∈ insert a S, q r = a := by
      rw [sum_insert has, sum_congr (s₁ := S) rfl hq, show q a = _ from Function.update_self ..]
      exact sub_add_cancel _ _
    refine ⟨q, ?_, ?_, fun b _ hb => heq.le.trans (hb _ (mem_insert_self ..))⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · rw [show q x = _ from Function.update_self ..]
        exact sub_nonneg.mpr (hu _ (hs _ (mem_insert_self ..)) fun y hy => (ha y hy).le)
      rw [hq _ hx]
      exact hp _ hx
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · refine Eq.trans (sum_congr rfl fun r hr => ite_eq_left ?_) heq
        rcases mem_insert.mp hr with rfl | hr
        · exact le_rfl
        exact (ha _ hr).le
      rw [sum_insert has, ite_eq_right (ha _ hx).not_ge, zero_add]
      exact (sum_congr rfl fun r hr => by rw [hq _ hr]).trans (he x hx)

private theorem sum_nested_entry (U V : Submodule ℝ (EuclideanSpace ℝ X)) (hle : U ≤ V) :
    ∑ i, ∑ j, entry U i j * entry V i j = (Module.finrank ℝ U : ℝ) := by
  rw [← sum_sq_entry]
  refine sum_congr rfl fun i _ => ?_
  let b := EuclideanSpace.basisFun X ℝ
  have h := V.starProjection_inner_eq_zero (b i) (U.starProjection (b i))
    (hle (U.starProjection_apply_mem _))
  rw [inner_sub_left, sub_eq_zero] at h
  simp only [entry, OrthonormalBasis.sum_sq_inner_left]
  simp_rw [real_inner_comm _ (V.starProjection _)]
  rw [OrthonormalBasis.sum_inner_mul_inner, real_inner_comm, ← h, real_inner_comm]
  exact U.re_inner_starProjection_eq_normSq _

private noncomputable def average (S : Finset ℝ) (p : ℝ → ℝ)
    (U : ℝ → Submodule ℝ (EuclideanSpace ℝ X)) (i j : X) : ℝ :=
  ∑ r ∈ S, p r * entry (U r) i j

private theorem sum_average (S : Finset ℝ) (p : ℝ → ℝ)
    (U : ℝ → Submodule ℝ (EuclideanSpace ℝ X)) (s t : Finset X) (A : X → X → ℝ) :
    ∑ i ∈ s, ∑ j ∈ t, A i j * average S p U i j =
      ∑ r ∈ S, p r * ∑ i ∈ s, ∑ j ∈ t, A i j * entry (U r) i j := by
  simp only [average, mul_sum, mul_left_comm (p _)]
  rw [sum_comm_cycle]

-- Refine the chain at the two sampled thresholds. A direction is counted only
-- when both projections contain it, so each marginal is squared.
private theorem average_sq_bound [Fintype κ] (S : Finset ℝ) (p : ℝ → ℝ)
    (hp : ∀ r ∈ S, 0 ≤ p r) (ht : ∑ r ∈ S, p r = 1)
    (c : κ → ℝ) (hc : ∀ w, ∑ r ∈ S, (if r ≤ c w then p r else 0) = c w)
    (U : ℝ → Submodule ℝ (EuclideanSpace ℝ X)) (hU : Antitone U)
    (hd : ∀ a, (Module.finrank ℝ (U a) : ℝ) ≤ 1 + ∑ w, if a ≤ c w then (1 : ℝ) else 0) :
    ∑ i, ∑ j, average S p U i j ^ 2 ≤ 1 + ∑ w, c w ^ 2 := by
  have h (r a : ℝ) : ∑ i, ∑ j, entry (U r) i j * entry (U a) i j ≤
      1 + ∑ w, if max r a ≤ c w then (1 : ℝ) else 0 := by
    rcases le_total r a with hra | hra
    · simp_rw [max_eq_right hra, mul_comm (entry (U r) _ _)]
      exact (sum_nested_entry _ _ (hU hra)).le.trans (hd _)
    rw [max_eq_left hra]
    exact (sum_nested_entry _ _ (hU hra)).le.trans (hd _)
  have step (r : ℝ) :
      ∑ i, ∑ j, average S p U i j * entry (U r) i j ≤
        1 + ∑ w, if r ≤ c w then c w else 0 := by
    simp_rw [mul_comm (average S p U _ _)]
    rw [sum_average]
    refine (sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h r a) (hp a ha)).trans_eq ?_
    simp only [mul_add, mul_one, sum_add_distrib, ht, mul_sum]
    rw [sum_comm (s := S)]
    congr 1
    exact sum_congr rfl fun w _ => by
      by_cases hw : r ≤ c w <;> simp [max_le_iff, hw, mul_ite, hc]
  simp_rw [sq]
  rw [sum_average]
  refine (sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (step r) (hp r hr)).trans_eq ?_
  simp only [mul_add, mul_one, sum_add_distrib, ht, mul_sum]
  rw [sum_comm (s := S)]
  congr 1
  refine sum_congr rfl fun w _ => ?_
  simp only [mul_ite, mul_zero]
  simpa only [sum_mul, ite_mul, zero_mul] using congrArg (· * c w) (hc w)

private theorem entry_le_one (U : Submodule ℝ (EuclideanSpace ℝ X)) (i : X) :
    entry U i i ≤ 1 := by
  have h := twice_inner_projection_le U (EuclideanSpace.basisFun X ℝ i)
    (EuclideanSpace.basisFun X ℝ i)
  rw [real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun X ℝ).orthonormal.1] at h
  unfold entry
  linarith

private theorem diagonal_entry_bound {p t e : ℝ} (ht : 0 < t) (hi : e ≤ 1) :
    diagonalCost p t + (2 / t * (p * e) - e ^ 2) ≤ 2 / t * p := by
  simp only [diagonalCost, div_eq_mul_inv]
  split
  · next htp =>
      have he := mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr ((one_le_div ht).mpr htp.le))
      rw [div_eq_mul_inv] at he
      linarith [sq_nonneg (1 - e)]
  · linarith [sq_nonneg (p * t⁻¹ - e)]

-- Complete the square at the unconstrained optimum or at the cap from the projection.
omit [Fintype X] in
private theorem rectangle_bound (s u : Finset X) (a P : X → X → ℝ)
    {x t : ℝ} (ht : 0 < t) (hx : (∑ i ∈ s, ∑ j ∈ u, a i j ^ 2) = x ^ 2)
    (hcap : 2 * (∑ i ∈ s, ∑ j ∈ u, a i j * P i j) ≤ (1 - charge x t) * x) :
    (charge x t) ^ 2 +
      (∑ i ∈ s, ∑ j ∈ u, (2 / t * (a i j * P i j) - P i j ^ 2)) ≤ rectangleCost x t := by
  have h (b : ℝ) (hb : 0 ≤ 1 / t - b) :
      (∑ i ∈ s, ∑ j ∈ u, (2 / t * (a i j * P i j) - P i j ^ 2)) ≤
        (1 / t - b) * ((1 - charge x t) * x) + b ^ 2 * x ^ 2 := by
    refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left hcap hb) _)
    rw [← hx]
    simp only [mul_sum, ← sum_add_distrib, div_eq_mul_inv]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
      linarith [sq_nonneg (P i j - b * a i j)]
  unfold rectangleCost
  split
  next htx =>
    have hu : 2 ≤ x / t := (le_div_iff₀ ht).mpr htx.le
    have hc : charge x t = 1 :=
      min_eq_left (le_max_of_le_right (by linarith))
    refine (add_le_add_right (h 0 (sub_nonneg.mpr (by positivity))) _).trans_eq ?_
    simp [hc]
  next htx =>
    split
    next htx' =>
      have hxp : 0 < x := by linarith
      have hu : x / t ≤ 2 := (div_le_iff₀ ht).mpr (by linarith)
      have hl : 1 / 2 ≤ x / t := (le_div_iff₀ ht).mpr (by linarith)
      have hc : charge x t = (2 * (x / t) - 1) / 3 := by
        rw [charge, max_eq_right (by linarith), min_eq_right (by linarith)]
      have hb : 0 ≤ 1 / t - (2 - x / t) / (3 * x) := by
        field_simp
        linarith
      refine (add_le_add_right (h _ hb) _).trans_eq ?_
      rw [hc]
      field_simp
      ring
    next htx' =>
      have hu : x / t ≤ 1 / 2 := (div_le_iff₀ ht).mpr (by linarith)
      refine (add_le_add_right (h (1 / t) (sub_nonneg.mpr le_rfl)) _).trans_eq ?_
      rw [charge, max_eq_left (by linarith), min_eq_right zero_le_one]
      ring

omit [Fintype X] in
private theorem rectangle_mass_sq {p : X → ℝ} (hp : ∀ i, 0 ≤ p i) (s u : Finset X) :
    (∑ i ∈ s, ∑ j ∈ u, (√(p i) * √(p j)) ^ 2) =
      (√(∑ i ∈ s, p i) * √(∑ j ∈ u, p j)) ^ 2 := by
  simp only [mul_pow, Real.sq_sqrt (hp _), Real.sq_sqrt (sum_nonneg fun _ _ => hp _),
    ← mul_sum, ← sum_mul]

private theorem average_cap {p : X → ℝ} (hp : ∀ i, 0 ≤ p i)
    (S : Finset ℝ) (μ : ℝ → ℝ) (hn : ∀ r ∈ S, 0 ≤ μ r) (ht : ∑ r ∈ S, μ r = 1)
    (U : ℝ → Submodule ℝ (EuclideanSpace ℝ X)) {s u : Finset X} (hd : Disjoint s u)
    {x c : ℝ} (hx : x = √(∑ i ∈ s, p i) * √(∑ j ∈ u, p j))
    (hc : ∑ r ∈ S, (if r ≤ c then μ r else 0) = c)
    (hbig : ∀ r, r ≤ c → massVector p s ∈ U r) :
    2 * (∑ i ∈ s, ∑ j ∈ u, (√(p i) * √(p j)) * average S μ U i j) ≤ (1 - c) * x := by
  rw [sum_average, mul_sum]
  have h : (1 - c) * x = ∑ r ∈ S, (μ r - (if r ≤ c then μ r else 0)) * x := by
    rw [← sum_mul, sum_sub_distrib, hc, ht]
  rw [h]
  refine sum_le_sum fun r hr => ?_
  rw [weighted_entry_sum, mul_left_comm]
  split
  · next h =>
      rw [Submodule.starProjection_eq_self_iff.mpr (hbig r h), inner_massVector_disjoint hd]
      simp
  rw [sub_zero]
  apply mul_le_mul_of_nonneg_left _ (hn r hr)
  have h := twice_inner_projection_le (U r) (massVector p s) (massVector p u)
  rwa [inner_massVector_disjoint hd, sub_zero, norm_massVector hp, norm_massVector hp, ← hx] at h

section Partition

variable [DecidableEq X] {C : κ → Set X × Set X}

private theorem disjoint_sides [∀ w, DecidablePred (· ∈ (C w).1)]
    [∀ w, DecidablePred (· ∈ (C w).2)]
    (hC : IsPartitionCover false (fun i j b => equality i j = b) Set.univ Set.univ C) (w : κ) :
    Disjoint (C w).1.toFinset (C w).2.toFinset := by
  refine disjoint_left.mpr fun i hi hj => ?_
  have h := hC.1 w i (Set.mem_univ i) (Set.mem_toFinset.mp hi)
    i (Set.mem_univ i) (Set.mem_toFinset.mp hj)
  simp [equality] at h

variable [Fintype κ]

private theorem sum_partition [∀ w, DecidablePred (· ∈ (C w).1)]
    [∀ w, DecidablePred (· ∈ (C w).2)]
    (hC : IsPartitionCover false (fun i j b => equality i j = b) Set.univ Set.univ C)
    (f : X → X → ℝ) :
    ∑ i, ∑ j, f i j = ∑ i, f i i +
      ∑ w, ∑ i ∈ (C w).1.toFinset, ∑ j ∈ (C w).2.toFinset, f i j := by
  have h (i j : X) : f i j = (if i = j then f i j else 0) +
      ∑ w, if i ∈ (C w).1 ∧ j ∈ (C w).2 then f i j else 0 := by
    by_cases hij : i = j
    · subst j
      have hn (w : κ) : ¬ (i ∈ (C w).1 ∧ i ∈ (C w).2) := fun hi =>
        disjoint_left.mp (disjoint_sides hC w) (Set.mem_toFinset.mpr hi.1)
          (Set.mem_toFinset.mpr hi.2)
      simp [hn]
    obtain ⟨w, hw, hu⟩ := hC.2 i (Set.mem_univ i) j (Set.mem_univ j) (by simp [equality, hij])
    rw [ite_eq_right hij, zero_add, sum_eq_single_of_mem w (mem_univ w), ite_eq_left hw]
    exact fun v _ hv => ite_eq_right fun h' => hv (hu v h')
  calc
    _ = ∑ i, ∑ j, ((if i = j then f i j else 0) +
        ∑ w, if i ∈ (C w).1 ∧ j ∈ (C w).2 then f i j else 0) :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => h i j
    _ = _ := by
      simp only [sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte]
      congr 1
      rw [sum_comm_cycle]
      refine sum_congr rfl fun w _ => ?_
      rw [← Set.filter_mem_univ_eq_toFinset, ← Set.filter_mem_univ_eq_toFinset, sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ (C w).1 <;> simp [hi, sum_filter]

-- At threshold r pay for the left mass vectors whose inclusion probability is at least r.
private theorem cost_at_scale [∀ w, DecidablePred (· ∈ (C w).1)]
    [∀ w, DecidablePred (· ∈ (C w).2)]
    (hC : IsPartitionCover false (fun i j b => equality i j = b) Set.univ Set.univ C)
    {p : X → ℝ} (hp : ∀ i, 0 ≤ p i) {x : κ → ℝ}
    (hx : ∀ w, x w = √(∑ i ∈ (C w).1.toFinset, p i) * √(∑ j ∈ (C w).2.toFinset, p j))
    {t : ℝ} (ht : 0 < t) :
    ∑ i, diagonalCost (p i) t ≤ 1 + ∑ w, rectangleCost (x w) t := by
  classical
  let c w := charge (x w) t
  let S := insert (1 : ℝ) (univ.image c)
  have hS (r) (hr : r ∈ S) : 0 ≤ r ∧ r ≤ 1 := by
    rcases mem_insert.mp hr with rfl | hr
    · exact ⟨zero_le_one, le_rfl⟩
    obtain ⟨w, _, rfl⟩ := mem_image.mp hr
    exact ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩
  obtain ⟨μ, hn, hw, _⟩ := threshold_weights S fun r hr => (hS r hr).1
  have hμ : ∑ r ∈ S, μ r = 1 :=
    (sum_congr rfl fun r hr => (ite_eq_left (hS r hr).2).symm).trans
      (hw 1 (mem_insert_self ..))
  have hc (w) := hw (c w) (mem_insert_of_mem (mem_image_of_mem c (mem_univ w)))
  let V w := massVector p (C w).1.toFinset
  let large (r : ℝ) := univ.filter fun w => r ≤ c w
  let U r := Submodule.span ℝ (↑(insert (massVector p univ) ((large r).image V)) :
    Set (EuclideanSpace ℝ X))
  have hdim (r) : (Module.finrank ℝ (U r) : ℝ) ≤
      1 + ∑ w, if r ≤ c w then (1 : ℝ) else 0 := by
    have h : Module.finrank ℝ (U r) ≤ (large r).card + 1 :=
      (finrank_span_finset_le_card _).trans ((card_insert_le ..).trans
        (Nat.add_le_add_right card_image_le 1))
    simp only [large, card_filter] at h
    rw [add_comm]
    exact_mod_cast h
  have hU : Antitone U := by
    intro r s hrs
    refine Submodule.span_mono (coe_subset.mpr (insert_subset_insert _ (image_mono V ?_)))
    intro w hw
    exact mem_filter.mpr ⟨mem_univ w, hrs.trans (mem_filter.mp hw).2⟩
  let Q := average S μ U
  have hsq := average_sq_bound S μ hn hμ c hc U hU hdim
  have hsum : ∑ i, ∑ j, (√(p i) * √(p j)) * Q i j = ∑ i, p i := by
    unfold Q
    rw [sum_average]
    have hfix (r) : (U r).starProjection (massVector p univ) = massVector p univ :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span (mem_insert_self ..))
    simp only [weighted_entry_sum, hfix, real_inner_self_eq_norm_sq, norm_massVector hp,
      Real.sq_sqrt (sum_nonneg fun _ _ => hp _), ← sum_mul, hμ, one_mul]
  let f (i j : X) := 2 / t * (√(p i) * √(p j) * Q i j) - Q i j ^ 2
  have htotal : ∑ i, ∑ j, f i j = 2 / t * (∑ i, p i) - ∑ i, ∑ j, Q i j ^ 2 := by
    simp only [f, sum_sub_distrib, ← mul_sum, hsum]
  have hdiag : ∑ i, (diagonalCost (p i) t + f i i) ≤ ∑ i, 2 / t * p i := by
    refine sum_le_sum fun i _ => ?_
    have hi : Q i i ≤ 1 := (sum_le_sum fun r hr =>
      mul_le_of_le_one_right (hn r hr) (entry_le_one (U r) i)).trans_eq hμ
    simpa only [f, Real.mul_self_sqrt (hp i)] using diagonal_entry_bound (p := p i) ht hi
  have hoff : ∑ w, (c w ^ 2 + ∑ i ∈ (C w).1.toFinset, ∑ j ∈ (C w).2.toFinset, f i j) ≤
      ∑ w, rectangleCost (x w) t := by
    refine sum_le_sum fun w _ => ?_
    refine rectangle_bound _ _ (fun i j => √(p i) * √(p j)) Q ht
      ((rectangle_mass_sq hp _ _).trans (congrArg (· ^ 2) (hx w).symm))
      (average_cap hp S μ hn hμ U (disjoint_sides hC w) (hx w) (hc w) ?_)
    exact fun r hr => Submodule.subset_span (mem_insert_of_mem (mem_image_of_mem V
      (show w ∈ large r from mem_filter.mpr ⟨mem_univ w, hr⟩)))
  rw [sum_partition hC] at htotal
  rw [sum_add_distrib, ← mul_sum] at hdiag
  rw [sum_add_distrib] at hoff
  change ∑ i, ∑ j, Q i j ^ 2 ≤ _ at hsq
  linarith only [htotal, hsq, hdiag, hoff]


omit [DecidableEq X] in
private theorem integrated_cost {p : X → ℝ} {x : κ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hp : ∀ i, 0 ≤ p i) (hpM : ∀ i, p i ≤ M)
    (hx : ∀ w, 0 ≤ x w) (hxM : ∀ w, 2 * x w ≤ M)
    (harea : M ^ 2 = (∑ i, p i ^ 2) + ∑ w, x w ^ 2)
    (h : ∀ t, 0 < t → ∑ i, diagonalCost (p i) t ≤ 1 + ∑ w, rectangleCost (x w) t) :
    2 * (∑ i, p i * (Real.log M - Real.log (p i))) ≤
      (8 / 3 * Real.log 2) * ∑ w, x w := by
  have hd := fun i => integral_diagonalCost (hp i) (hpM i)
  have hr := fun w => integral_rectangleCost (hx w) (hxM w)
  have hdi : IntervalIntegrable (fun t => ∑ i, diagonalCost (p i) t)
      MeasureTheory.volume 0 M := by
    simpa only [sum_fn] using
      IntervalIntegrable.sum univ (f := fun i => diagonalCost (p i)) fun i _ => (hd i).1
  have hri : IntervalIntegrable (fun t => ∑ w, rectangleCost (x w) t)
      MeasureTheory.volume 0 M := by
    simpa only [sum_fn] using
      IntervalIntegrable.sum univ (f := fun w => rectangleCost (x w)) fun w _ => (hr w).1
  have hi := intervalIntegral.integral_mono_on_of_le_Ioo hM hdi
    ((intervalIntegrable_const (c := (1 : ℝ))).add hri) fun t ht => h t ht.1
  rw [intervalIntegral.integral_add intervalIntegrable_const hri,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one,
    integral_finsetSum (f := fun i => diagonalCost (p i)) (fun i _ => (hd i).1),
    integral_finsetSum (f := fun w => rectangleCost (x w)) (fun w _ => (hr w).1)] at hi
  simp only [fun i => (hd i).2, fun w => (hr w).2, sum_add_distrib, sum_sub_distrib,
    ← sum_div, mul_assoc, ← mul_sum] at hi
  have hdiv : (∑ i, p i ^ 2) / M + (∑ w, x w ^ 2) / M = M := by
    rw [← add_div, ← harea, sq, mul_self_div_self]
  linarith only [hi, hdiv]

private theorem partition_area [∀ w, DecidablePred (· ∈ (C w).1)]
    [∀ w, DecidablePred (· ∈ (C w).2)]
    (hC : IsPartitionCover false (fun i j b => equality i j = b) Set.univ Set.univ C)
    {p : X → ℝ} (hp : ∀ i, 0 ≤ p i) :
    (∑ i, p i) ^ 2 = (∑ i, p i ^ 2) +
      ∑ w, (√(∑ i ∈ (C w).1.toFinset, p i) * √(∑ j ∈ (C w).2.toFinset, p j)) ^ 2 := by
  have h := sum_partition hC (fun i j => (√(p i) * √(p j)) ^ 2)
  rw [rectangle_mass_sq hp univ univ, Real.mul_self_sqrt (sum_nonneg fun _ _ => hp _)] at h
  simpa only [Real.mul_self_sqrt (hp _), rectangle_mass_sq hp] using h

open Classical in
/-- Weighted entropy lower bound on the sum of the geometric means of the side masses
in an unambiguous cover of inequality. Masses may be zero and need not sum to one. -/
theorem IsPartitionCover.entropy_le_of_ne (hC : IsPartitionCover false
    (fun i j b => equality i j = b) Set.univ Set.univ C)
    {p : X → ℝ} (hp : ∀ i, 0 ≤ p i) :
    2 * (∑ i, p i * (Real.log (∑ j, p j) - Real.log (p i))) ≤
      (8 / 3 * Real.log 2) *
        ∑ w, √(∑ i ∈ (C w).1.toFinset, p i) * √(∑ j ∈ (C w).2.toFinset, p j) := by
  refine integrated_cost (sum_nonneg fun _ _ => hp _) hp
    (fun i => single_le_sum (f := p) (fun j _ => hp j) (mem_univ i))
    (fun _ => by positivity) ?_ (partition_area hC hp) (fun _ ht =>
      cost_at_scale hC hp (fun _ => rfl) ht)
  intro w
  have h := sum_le_univ_sum_of_nonneg (s := (C w).1.toFinset ∪ (C w).2.toFinset) hp
  rw [sum_union (disjoint_sides hC w)] at h
  apply le_trans _ h
  have ha := sum_nonneg (s := (C w).1.toFinset) fun i _ => hp i
  have hb := sum_nonneg (s := (C w).2.toFinset) fun i _ => hp i
  exact two_mul_le_add_of_sq_le_mul ha hb (by rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb])

end Partition

/-! ### Local witness costs -/

-- Count the incidences of the set system by witness and by input.
private theorem sum_incidence [DecidableEq κ] {s : Finset κ} {A : X → Finset κ}
    (hs : ∀ i, A i ⊆ s) (p : X → ℝ) (r : κ → ℝ) :
    ∑ w : s, (∑ i ∈ {i | w.val ∈ A i}.toFinset, p i) * r w =
      ∑ i, p i * (∑ w ∈ A i, r w) := by
  rw [sum_coe_sort s (fun w => (∑ i ∈ {i | w ∈ A i}.toFinset, p i) * r w)]
  simp only [← Set.filter_mem_univ_eq_toFinset, Set.mem_ofPred_eq, sum_mul, sum_filter, mul_sum,
    ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hs i)]

private theorem weighted_sqrt_le {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r) :
    2 * (√a * √b) ≤ a * r + b * r⁻¹ := by
  apply two_mul_le_add_of_sq_le_mul (by positivity) (by positivity)
  rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb, mul_mul_mul_comm a r, mul_inv_cancel₀ hr.ne',
    mul_one]

section SetPairs

variable [DecidableEq κ] [DecidableEq X] {A B : X → Finset κ}

private theorem weighted_one_cross (h : ∀ i j, (A i ∩ B j).card = if i = j then 0 else 1)
    {p : X → ℝ} (hp : ∀ i, 0 ≤ p i) {r : κ → ℝ} (hr : ∀ w, 0 < r w) :
    4 * (∑ i, p i * (Real.log (∑ j, p j) - Real.log (p i))) ≤
      (8 / 3 * Real.log 2) *
        ∑ i, p i * ((∑ w ∈ A i, r w) + ∑ w ∈ B i, (r w)⁻¹) := by
  classical
  let s := univ.biUnion fun i => A i ∪ B i
  have hs (i : X) : A i ∪ B i ⊆ s :=
    subset_biUnion_of_mem (fun j => A j ∪ B j) (mem_univ i)
  have ha (i : X) := subset_union_left.trans (hs i)
  have hb (i : X) := subset_union_right.trans (hs i)
  let C (w : s) : Set X × Set X := ({i | w.val ∈ A i}, {j | w.val ∈ B j})
  have hC : IsPartitionCover false (fun i j b => equality i j = b) Set.univ Set.univ C := by
    constructor
    · intro w i _ hi j _ hj
      have hij : i ≠ j := by
        rintro rfl
        have hx : (A i ∩ B i).card = 0 := by simp [h]
        exact (card_pos.mpr ⟨w.val, mem_inter.mpr ⟨hi, hj⟩⟩).ne' hx
      simp [equality, hij]
    intro i _ j _ hij
    have hne : i ≠ j := by simpa [equality] using hij
    obtain ⟨w, hw⟩ := card_eq_one.mp ((h i j).trans (ite_eq_right hne))
    have hw' := mem_inter.mp (hw.symm ▸ mem_singleton_self w : w ∈ A i ∩ B j)
    refine ⟨⟨w, ha i hw'.1⟩, hw', fun v hv => Subtype.ext ?_⟩
    exact mem_singleton.mp (hw ▸ (mem_inter.mpr hv : v.val ∈ A i ∩ B j))
  have hc : 0 ≤ 8 / 3 * Real.log 2 :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  have he := hC.entropy_le_of_ne hp
  have hu := sum_le_sum (s := univ) fun w _ =>
    weighted_sqrt_le (sum_nonneg (s := (C w).1.toFinset) fun i _ => hp i)
      (sum_nonneg (s := (C w).2.toFinset) fun j _ => hp j) (hr w.val)
  rw [← mul_sum, sum_add_distrib, sum_incidence ha p r,
    sum_incidence hb p (fun w => (r w)⁻¹)] at hu
  simp only [← sum_add_distrib, ← mul_add] at hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu hc)
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc, mul_left_comm (8 / 3 * Real.log 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [C, ← Set.filter_mem_univ_eq_toFinset, Set.mem_ofPred_eq] using he

/-- A Kraft inequality for 1-cross intersecting set pairs. Each witness may be assigned
any positive cost on Alice's side, with its reciprocal charged on Bob's side. -/
theorem sum_exp_le_one_of_one_cross
    (h : ∀ i j, (A i ∩ B j).card = if i = j then 0 else 1)
    {r : κ → ℝ} (hr : ∀ w, 0 < r w) :
    ∑ i, Real.exp (-(2 / 3 * Real.log 2) *
      ((∑ w ∈ A i, r w) + ∑ w ∈ B i, (r w)⁻¹)) ≤ 1 := by
  let L (i : X) := (∑ w ∈ A i, r w) + ∑ w ∈ B i, (r w)⁻¹
  let p (i : X) := Real.exp (-(2 / 3 * Real.log 2) * L i)
  change ∑ i, p i ≤ 1
  by_contra! hgt
  have ht := weighted_one_cross h (p := p) (fun _ => (Real.exp_pos _).le) hr
  have hlog (i : X) : 4 * (p i * (Real.log (∑ j, p j) - Real.log (p i))) =
      4 * Real.log (∑ j, p j) * p i + (8 / 3 * Real.log 2) * (p i * L i) := by
    rw [show Real.log (p i) = _ from Real.log_exp (-(2 / 3 * Real.log 2) * L i)]
    ring
  rw [mul_sum] at ht
  simp only [hlog, sum_add_distrib, ← mul_sum] at ht
  have hpos := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (Real.log_pos hgt))
    (zero_lt_one.trans hgt)
  exact (not_le_of_gt (lt_add_of_pos_left _ hpos)) ht

/-- A 1-cross intersecting set pair system with local bounds `a` and `b` has at most
`exp ((4 / 3) * log 2 * √(a b))` pairs. The exponent coefficient is strictly below one.
This is an original improvement on [KingMagnanPalmer2026, Theorem 1, p. 2]. -/
theorem card_le_exp_of_one_cross {a b : ℕ}
    (h : ∀ i j, (A i ∩ B j).card = if i = j then 0 else 1)
    (ha : ∀ i, (A i).card ≤ a) (hb : ∀ i, (B i).card ≤ b) :
    (Fintype.card X : ℝ) ≤ Real.exp (4 / 3 * Real.log 2 * √((a : ℝ) * b)) := by
  have hc : 0 ≤ 8 / 3 * Real.log 2 :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  by_cases hX : Fintype.card X ≤ 1
  · exact (show (Fintype.card X : ℝ) ≤ 1 by exact_mod_cast hX).trans
      (Real.one_le_exp_iff.mpr (by positivity))
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp (lt_of_not_ge hX)
  have hone := (h i j).trans (ite_eq_right hij)
  have ha' : (0 : ℝ) < a := by
    exact_mod_cast (show 0 < a from (zero_lt_one.trans_le
      (hone.ge.trans (card_le_card inter_subset_left))).trans_le (ha i))
  have hb' : (0 : ℝ) < b := by
    exact_mod_cast (show 0 < b from (zero_lt_one.trans_le
      (hone.ge.trans (card_le_card inter_subset_right))).trans_le (hb j))
  let r := √(b : ℝ) / √(a : ℝ)
  have hr : 0 < r := by
    unfold r
    positivity
  have he := sum_exp_le_one_of_one_cross h (r := fun _ => r) (fun _ => hr)
  let d := 4 / 3 * Real.log 2 * √((a : ℝ) * b)
  have hm : (Fintype.card X : ℝ) * Real.exp (-d) ≤ 1 := by
    refine le_trans ?_ he
    rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun k _ => Real.exp_le_exp.mpr ?_
    have hbound : ((A k).card : ℝ) * r + ((B k).card : ℝ) * r⁻¹ ≤
        2 * √((a : ℝ) * b) := by
      refine (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ha k)) hr.le)
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hb k)) (inv_nonneg.mpr hr.le))).trans_eq ?_
      rw [Real.sqrt_mul ha'.le]
      unfold r
      field_simp
      rw [Real.sq_sqrt ha'.le, Real.sq_sqrt hb'.le]
      ring
    simp only [sum_const, nsmul_eq_mul]
    unfold d
    linarith only [mul_le_mul_of_nonneg_left hbound hc]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul] at hm
  exact hm

end SetPairs

open Classical in
/-- A partition cover of a relation containing a forced inequality submatrix. If each
selected row and each selected column occurs in at most `n` rectangles, the order of the
submatrix satisfies `m³ ≤ 2^(4n)`. Only the selected inputs incur a local bound. -/
theorem IsPartitionCover.card_le_pow_of_ne_submatrix [Fintype κ] {Y Z : Type*}
    {R : Y → Z → Bool → Prop} {z : Bool} {S : Set Y} {T : Set Z}
    {C : κ → Set Y × Set Z} (hC : IsPartitionCover z R S T C)
    {x : X → S} {y : X → T}
    (hd : ∀ i, ¬R (x i) (y i) z) (ho : ∀ i j, i ≠ j → ¬R (x i) (y j) (!z))
    {n : ℕ} (ha : ∀ i, (univ.filter fun w => (x i).val ∈ (C w).1).card ≤ n)
    (hb : ∀ j, (univ.filter fun w => (y j).val ∈ (C w).2).card ≤ n) :
    Fintype.card X ^ 3 ≤ 2 ^ (4 * n) := by
  let A i := univ.filter fun w => (x i).val ∈ (C w).1
  let B j := univ.filter fun w => (y j).val ∈ (C w).2
  have h (i j : X) : (A i ∩ B j).card = if i = j then 0 else 1 := by
    split
    · next hij =>
        subst j
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro w hw
        obtain ⟨hi, hj⟩ := mem_inter.mp hw
        exact hd i (hC.1 w _ (x i).prop (mem_filter.mp hi).2 _ (y i).prop (mem_filter.mp hj).2)
    · next hij =>
        rw [card_eq_one_iff_existsUnique]
        simpa [A, B] using hC.2 _ (x i).prop _ (y j).prop (ho i j hij)
  have he := card_le_exp_of_one_cross h ha hb
  rw [Real.sqrt_mul_self (Nat.cast_nonneg _)] at he
  have hc := pow_le_pow_left₀ (Nat.cast_nonneg _) he 3
  rw [← Real.exp_natCast_mul, show (↑(3 : ℕ) : ℝ) * (4 / 3 * Real.log 2 * n) =
    ((4 * n : ℕ) : ℝ) * Real.log 2 by
      push_cast
      ring, Real.exp_natCast_mul,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hc
  exact_mod_cast hc

end Cslib.Communication.Nondeterministic
