/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/InnerProductSpace/Projection/Minimal.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Tactic.Linarith

/-!
# Metric projection onto a complete convex set

For a nonempty complete convex set `K` in a real inner product space, every point `y` has a
unique nearest point in `K` (`exists_norm_eq_iInf_of_complete_convex` in Mathlib).
`metricProjection K y` chooses it. Mathlib names this map only for subspaces
(`Submodule.orthogonalProjection`), so here it is defined for arbitrary convex sets. When `K` is
empty, incomplete or nonconvex the value is unspecified and every lemma below assumes all three
hypotheses.

## Main definitions

* `Cslib.metricProjection K y`: the nearest point of `K` to `y`.
* `Cslib.distToSet S x`: Euclidean distance `‖x - metricProjection S x‖` to a complete convex set.
* `Cslib.nonposOrthant L`: the closed convex cone `{z : EuclideanSpace ℝ L | ∀ l, z l ≤ 0}`.

## Main results

* `Cslib.metricProjection_mem`, `Cslib.norm_sub_metricProjection`: the projection lies in `K` and
  attains `⨅ w : K, ‖y - w‖`.
* `Cslib.inner_sub_metricProjection_le_zero`: the variational inequality
  `⟪y - Π y, z - Π y⟫ ≤ 0` for `z ∈ K`.
* `Cslib.metricProjection_eq_iff`: a point of `K` is the projection iff it satisfies the
  variational inequality.
* `Cslib.metricProjection_eq_iff_forall_norm_le`: a point of `K` is the projection iff it is a
  nearest point of `K`.
* `Cslib.metricProjection_eq_self`: points of `K` are fixed.
* `Cslib.norm_metricProjection_sub_le`: the Pythagorean inequality `‖Π y - z‖ ≤ ‖y - z‖` for
  `z ∈ K`, [Hazan2022] Theorem 2.1.
* `Cslib.lipschitzWith_metricProjection`: the projection is nonexpansive.
* `Cslib.convexOn_univ_distToSet`, `Cslib.convexOn_distToSet`: Euclidean distance to a complete
  convex set is convex.
* `Cslib.exists_strict_sep_compact_complete`: strict separating hyperplane between disjoint compact
  convex and complete convex sets.
* `Cslib.metricProjection_nonposOrthant`, `Cslib.sub_metricProjection_nonposOrthant`,
  `Cslib.norm_sub_metricProjection_nonposOrthant_sq`: closed-form projection onto `ℝ_{\le 0}^L`.

## References

* [Hazan2022]
-/

public section

open scoped RealInnerProductSpace

namespace Cslib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The metric projection onto `K`: a point of `K` nearest to `y`. It is well defined (and unique)
when `K` is nonempty, complete and convex; otherwise its value is unspecified. -/
noncomputable def metricProjection (K : Set E) (y : E) : E :=
  open Classical in
  if h : ∃ x ∈ K, ‖y - x‖ = ⨅ w : K, ‖y - w‖ then h.choose else y

variable {K : Set E}

theorem metricProjection_spec (hne : K.Nonempty) (hc : IsComplete K) (hK : Convex ℝ K) (y : E) :
    metricProjection K y ∈ K ∧ ‖y - metricProjection K y‖ = ⨅ w : K, ‖y - w‖ := by
  have h := exists_norm_eq_iInf_of_complete_convex hne hc hK y
  simp only [metricProjection, h, ↓reduceDIte]
  exact h.choose_spec

theorem metricProjection_mem (hne : K.Nonempty) (hc : IsComplete K) (hK : Convex ℝ K) (y : E) :
    metricProjection K y ∈ K :=
  (metricProjection_spec hne hc hK y).1

theorem norm_sub_metricProjection (hne : K.Nonempty) (hc : IsComplete K) (hK : Convex ℝ K)
    (y : E) : ‖y - metricProjection K y‖ = ⨅ w : K, ‖y - w‖ :=
  (metricProjection_spec hne hc hK y).2

/-- The variational inequality characterizing the projection. -/
theorem inner_sub_metricProjection_le_zero (hc : IsComplete K) (hK : Convex ℝ K) (y : E)
    {z : E} (hz : z ∈ K) :
    ⟪y - metricProjection K y, z - metricProjection K y⟫ ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero hK (metricProjection_mem ⟨z, hz⟩ hc hK y)).mp
    (norm_sub_metricProjection ⟨z, hz⟩ hc hK y) z hz

/-- A point of `K` is the projection of `y` iff it satisfies the variational inequality. -/
theorem metricProjection_eq_iff (hc : IsComplete K) (hK : Convex ℝ K)
    {y x : E} (hx : x ∈ K) :
    metricProjection K y = x ↔ ∀ z ∈ K, ⟪y - x, z - x⟫ ≤ 0 := by
  refine ⟨fun h => h ▸ fun z hz => inner_sub_metricProjection_le_zero hc hK y hz,
    fun h => ?_⟩
  set p := metricProjection K y
  have h1 : ⟪y - p, x - p⟫ ≤ 0 := inner_sub_metricProjection_le_zero hc hK y hx
  have h2 := h p (metricProjection_mem ⟨x, hx⟩ hc hK y)
  have hsum : ‖p - x‖ ^ 2 = ⟪y - p, x - p⟫ + ⟪y - x, p - x⟫ := by
    rw [← real_inner_self_eq_norm_sq, show y - x = (y - p) + (p - x) by abel, inner_add_left,
      show x - p = -(p - x) by abel, inner_neg_right]
    ring
  have hp : ‖p - x‖ ^ 2 ≤ 0 := by linarith
  have : ‖p - x‖ = 0 := by nlinarith [norm_nonneg (p - x)]
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

/-- A point of `K` is the projection of `y` iff it is a nearest point of `K` to `y`. -/
theorem metricProjection_eq_iff_forall_norm_le (hc : IsComplete K)
    (hK : Convex ℝ K) {y x : E} (hx : x ∈ K) :
    metricProjection K y = x ↔ ∀ z ∈ K, ‖y - x‖ ≤ ‖y - z‖ := by
  rw [metricProjection_eq_iff hc hK hx, ← norm_eq_iInf_iff_real_inner_le_zero hK hx]
  have hbdd : BddBelow (Set.range fun w : K => ‖y - w‖) :=
    ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩
  have : Nonempty K := ⟨⟨x, hx⟩⟩
  refine ⟨fun h z hz => h ▸ ciInf_le hbdd ⟨z, hz⟩, fun h => ?_⟩
  exact le_antisymm (le_ciInf fun w => h w w.property) (ciInf_le hbdd ⟨x, hx⟩)

/-- Pythagoras for projections ([Hazan2022] Theorem 2.1): projecting onto `K` does not increase
the distance to any point of `K`. -/
theorem norm_metricProjection_sub_le (hc : IsComplete K)
    (hK : Convex ℝ K) (y : E) {z : E} (hz : z ∈ K) :
    ‖metricProjection K y - z‖ ≤ ‖y - z‖ := by
  set x := metricProjection K y
  have h := inner_sub_metricProjection_le_zero hc hK y hz
  have hsq : ‖y - z‖ ^ 2 = ‖y - x‖ ^ 2 + ‖x - z‖ ^ 2 - 2 * ⟪y - x, z - x⟫ := by
    rw [show y - z = (y - x) - (z - x) by abel, norm_sub_sq_real, norm_sub_rev z x]
    ring
  have h2 : ‖x - z‖ ^ 2 ≤ ‖y - z‖ ^ 2 := by nlinarith [sq_nonneg ‖y - x‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

/-- Points of `K` are fixed by the projection. -/
theorem metricProjection_eq_self (hc : IsComplete K) (hK : Convex ℝ K)
    {y : E} (hy : y ∈ K) : metricProjection K y = y := by
  have h := norm_metricProjection_sub_le hc hK y hy
  rw [sub_self, norm_zero] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-- The projection is nonexpansive: `‖Π y - Π y'‖ ≤ ‖y - y'‖`. -/
theorem norm_metricProjection_sub_metricProjection_le (hne : K.Nonempty) (hc : IsComplete K)
    (hK : Convex ℝ K) (y y' : E) :
    ‖metricProjection K y - metricProjection K y'‖ ≤ ‖y - y'‖ := by
  set p := metricProjection K y
  set p' := metricProjection K y'
  have h1 : ⟪y - p, p' - p⟫ ≤ 0 :=
    inner_sub_metricProjection_le_zero hc hK y (metricProjection_mem hne hc hK y')
  have h2 : ⟪y' - p', p - p'⟫ ≤ 0 :=
    inner_sub_metricProjection_le_zero hc hK y' (metricProjection_mem hne hc hK y)
  -- `‖p - p'‖² ≤ ⟪y - y', p - p'⟫ ≤ ‖y - y'‖ ‖p - p'‖`
  have hkey : ‖p - p'‖ ^ 2 ≤ ⟪y - y', p - p'⟫ := by
    have e : ⟪y - y', p - p'⟫ = ‖p - p'‖ ^ 2 - ⟪y - p, p' - p⟫ - ⟪y' - p', p - p'⟫ := by
      rw [← real_inner_self_eq_norm_sq,
        show y - y' = (y - p) - (y' - p') + (p - p') by abel, inner_add_left, inner_sub_left,
        show p - p' = -(p' - p) by abel, inner_neg_right, inner_neg_right]
      ring
    linarith
  have hcs := real_inner_le_norm (y - y') (p - p')
  rcases (norm_nonneg (p - p')).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact norm_nonneg _
  · nlinarith

/-- The projection is `1`-Lipschitz. -/
theorem lipschitzWith_metricProjection (hne : K.Nonempty) (hc : IsComplete K)
    (hK : Convex ℝ K) : LipschitzWith 1 (metricProjection K) :=
  LipschitzWith.of_dist_le_mul fun y y' => by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using
      norm_metricProjection_sub_metricProjection_le hne hc hK y y'

/-! ### Distance to a complete convex set and strict separation -/

/-- Distance `‖x - metricProjection S x‖` from `x` to a nonempty complete convex set `S`. -/
@[expose] noncomputable def distToSet (S : Set E) (x : E) : ℝ :=
  ‖x - metricProjection S x‖

omit [InnerProductSpace ℝ E] in
theorem distToSet_nonneg (S : Set E) (x : E) : 0 ≤ distToSet S x :=
  norm_nonneg _

theorem distToSet_le_norm_sub {S : Set E} (hc : IsComplete S) (hS : Convex ℝ S)
    {s : E} (hs : s ∈ S) (x : E) :
    distToSet S x ≤ ‖x - s‖ := by
  rw [distToSet, norm_sub_metricProjection ⟨s, hs⟩ hc hS x]
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ (⟨s, hs⟩ : S)

theorem distToSet_eq_zero_of_mem {S : Set E} (hc : IsComplete S) (hS : Convex ℝ S)
    {x : E} (hx : x ∈ S) : distToSet S x = 0 :=
  le_antisymm ((distToSet_le_norm_sub hc hS hx x).trans_eq (by simp)) (distToSet_nonneg S x)

theorem distToSet_pos_of_not_mem {S : Set E} (hne : S.Nonempty) (hc : IsComplete S)
    (hS : Convex ℝ S) {x : E} (hx : x ∉ S) : 0 < distToSet S x :=
  (distToSet_nonneg S x).lt_of_ne' fun h =>
    hx ((sub_eq_zero.mp (norm_eq_zero.mp h)) ▸ metricProjection_mem hne hc hS x)

theorem continuous_distToSet {S : Set E} (hne : S.Nonempty) (hc : IsComplete S)
    (hS : Convex ℝ S) : Continuous (distToSet S) :=
  (continuous_id.sub (lipschitzWith_metricProjection hne hc hS).continuous).norm

/-- Euclidean distance `distToSet S` to a nonempty complete convex set `S` is convex on the ambient
space. -/
theorem convexOn_univ_distToSet {S : Set E} (hne : S.Nonempty) (hc : IsComplete S)
    (hS : Convex ℝ S) : ConvexOn ℝ Set.univ (distToSet S) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  calc distToSet S (a • x + b • y)
      ≤ ‖(a • x + b • y) - (a • metricProjection S x + b • metricProjection S y)‖ :=
        distToSet_le_norm_sub hc hS
          (hS (metricProjection_mem hne hc hS x) (metricProjection_mem hne hc hS y) ha hb hab) _
    _ = ‖a • (x - metricProjection S x) + b • (y - metricProjection S y)‖ := by
        rw [smul_sub, smul_sub, add_sub_add_comm]
    _ ≤ ‖a • (x - metricProjection S x)‖ + ‖b • (y - metricProjection S y)‖ :=
        norm_add_le _ _
    _ = a • distToSet S x + b • distToSet S y := by
        simp only [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb, distToSet, smul_eq_mul]

/-- Euclidean distance `distToSet S` to a nonempty complete convex set `S` is convex on every
convex subset `K`. -/
theorem convexOn_distToSet {K S : Set E} (hK : Convex ℝ K) (hne : S.Nonempty)
    (hc : IsComplete S) (hS : Convex ℝ S) : ConvexOn ℝ K (distToSet S) :=
  (convexOn_univ_distToSet hne hc hS).subset (Set.subset_univ K) hK

/-- Separating-hyperplane lemma: if `C` is nonempty, compact, convex and `S` is nonempty, complete,
convex, and `Disjoint C S`, then a nearest point `c₀ ∈ C` to `S` gives `δ = distToSet S c₀ > 0`
separating `S` and `C` by `⟪c₀ - Π_S c₀, s⟫ ≤ ⟪c₀ - Π_S c₀, Π_S c₀⟫` for all `s ∈ S` and
`⟪c₀ - Π_S c₀, Π_S c₀⟫ + δ ^ 2 ≤ ⟪c₀ - Π_S c₀, v⟫` for all `v ∈ C`. -/
theorem exists_strict_sep_compact_complete {C S : Set E}
    (hCne : C.Nonempty) (hCcmp : IsCompact C) (hCcvx : Convex ℝ C)
    (hSne : S.Nonempty) (hSc : IsComplete S) (hScvx : Convex ℝ S)
    (hdisj : Disjoint C S) :
    ∃ (c₀ : E) (δ : ℝ), c₀ ∈ C ∧ 0 < δ ∧
      (∀ v ∈ C, δ ≤ distToSet S v) ∧
      (∀ s ∈ S, ⟪c₀ - metricProjection S c₀, s⟫ ≤
        ⟪c₀ - metricProjection S c₀, metricProjection S c₀⟫) ∧
      (∀ v ∈ C,
        ⟪c₀ - metricProjection S c₀, metricProjection S c₀⟫ + δ ^ 2 ≤
          ⟪c₀ - metricProjection S c₀, v⟫) := by
  obtain ⟨c₀, hc₀_mem, hc₀_min⟩ :=
    hCcmp.exists_isMinOn hCne (continuous_distToSet hSne hSc hScvx).continuousOn
  have hc₀_not : c₀ ∉ S := Set.disjoint_left.mp hdisj hc₀_mem
  set s₀ := metricProjection S c₀
  have hs₀_mem : s₀ ∈ S := metricProjection_mem hSne hSc hScvx c₀
  set δ := distToSet S c₀
  have hδ_pos : 0 < δ := distToSet_pos_of_not_mem hSne hSc hScvx hc₀_not
  refine ⟨c₀, δ, hc₀_mem, hδ_pos, fun v hv => hc₀_min hv, ?_, ?_⟩
  · intro s hs
    linarith [inner_sub_right (𝕜 := ℝ) (c₀ - s₀) s s₀,
      inner_sub_metricProjection_le_zero hSc hScvx c₀ hs]
  · intro v hv
    have hproj : metricProjection C s₀ = c₀ :=
      (metricProjection_eq_iff_forall_norm_le hCcmp.isComplete hCcvx hc₀_mem).mpr fun z hz => by
        rw [norm_sub_rev s₀ c₀, norm_sub_rev s₀ z]
        exact (hc₀_min hz).trans (distToSet_le_norm_sub hSc hScvx hs₀_mem z)
    have hvi := (metricProjection_eq_iff hCcmp.isComplete hCcvx hc₀_mem).mp hproj v hv
    have hself : ⟪c₀ - s₀, c₀ - s₀⟫ = δ ^ 2 := real_inner_self_eq_norm_sq _
    simp only [inner_sub_left, inner_sub_right, real_inner_comm c₀ s₀] at hvi hself ⊢
    linarith

/-! ### Projection onto the nonpositive orthant `ℝ_{\le 0}^L` -/

section NonposOrthant

/-- The closed convex **nonpositive orthant** `{z ∈ ℝ^L | ∀ l, z l ≤ 0}` in `EuclideanSpace ℝ L`. -/
@[expose] def nonposOrthant (L : Type*) : Set (EuclideanSpace ℝ L) :=
  {z | ∀ l, z l ≤ 0}

variable {L : Type*}

theorem zero_mem_nonposOrthant : (0 : EuclideanSpace ℝ L) ∈ nonposOrthant L :=
  fun _ => le_rfl

theorem convex_nonposOrthant : Convex ℝ (nonposOrthant L) := by
  intro x hx y hy a b ha hb _ l
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith [hx l, hy l]

theorem isClosed_nonposOrthant : IsClosed (nonposOrthant L) := by
  have heq : nonposOrthant L = ⋂ l : L, {z : EuclideanSpace ℝ L | z l ≤ 0} := by
    ext z
    simp [nonposOrthant]
  rw [heq]
  exact isClosed_iInter fun l => isClosed_le (PiLp.continuous_apply 2 _ l) continuous_const

theorem isComplete_nonposOrthant : IsComplete (nonposOrthant L) :=
  isClosed_nonposOrthant.isComplete

variable [Fintype L]

/-- The Euclidean `metricProjection` of `y` onto `nonposOrthant L` is the coordinatewise negative
part `l ↦ min 0 (y l)`. -/
theorem metricProjection_nonposOrthant (y : EuclideanSpace ℝ L) :
    metricProjection (nonposOrthant L) y = WithLp.toLp 2 (fun l => min 0 (y l)) := by
  have hmem : (WithLp.toLp 2 fun l => min 0 (y l)) ∈ nonposOrthant L :=
    fun l => min_le_left 0 (y l)
  rw [metricProjection_eq_iff isComplete_nonposOrthant convex_nonposOrthant hmem]
  intro z hz
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine Finset.sum_nonpos fun l _ => ?_
  simp only [WithLp.ofLp_sub, Pi.sub_apply]
  rcases le_total (y l) 0 with hyl | hyl
  · rw [min_eq_right hyl, sub_self, mul_zero]
  · rw [min_eq_left hyl, sub_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (hz l) hyl

/-- Coordinatewise, subtracting the projection onto `nonposOrthant L` yields the positive part
`l ↦ max 0 (y l)`. -/
theorem sub_metricProjection_nonposOrthant (y : EuclideanSpace ℝ L) :
    y - metricProjection (nonposOrthant L) y = WithLp.toLp 2 (fun l => max 0 (y l)) := by
  rw [metricProjection_nonposOrthant]
  ext l
  simp only [WithLp.ofLp_sub, Pi.sub_apply]
  rcases le_total 0 (y l) with h | h
  · rw [min_eq_left h, max_eq_right h, sub_zero]
  · rw [min_eq_right h, max_eq_left h, sub_self]

/-- The squared distance of `y` to `nonposOrthant L` equals `∑ l, max 0 (y l) ^ 2`. -/
theorem norm_sub_metricProjection_nonposOrthant_sq (y : EuclideanSpace ℝ L) :
    ‖y - metricProjection (nonposOrthant L) y‖ ^ 2 = ∑ l, max 0 (y l) ^ 2 := by
  rw [sub_metricProjection_nonposOrthant, EuclideanSpace.real_norm_sq_eq]

end NonposOrthant

end Cslib
