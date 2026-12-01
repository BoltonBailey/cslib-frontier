/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.Toolkit
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Convexity in complete CAT(0) spaces

Facts about midpoints in a complete CAT(0) space `Y`, derived from the CN inequality alone.

* **Midpoints of two sides.** For a triangle `a, b, c`, the midpoints of `[a, b]` and `[a, c]` are
  at most `|bc| / 2` apart (`Cslib.CAT0.dist_mid_mid_le`), so the midpoints of two segments are at
  most the mean of the distances of their ends apart (`Cslib.CAT0.dist_mid_mid_le_add`, Busemann
  convexity at midpoints) [BridsonHaefliger1999, II.2.2].
* **Isometries.** An isometry maps midpoints to midpoints (`Cslib.CAT0.mid_apply`), so its
  displacement `x ↦ |x T(x)|` is convex at midpoints (`Cslib.CAT0.dist_mid_apply_le`).
* **Convex sets** (`Cslib.CAT0.MidConvex` of `Toolkit.lean`: closed under midpoints): closed
  balls, sublevel sets of displacements, and intersections. The squared distance to a nonempty
  convex set is convex at midpoints (`Cslib.CAT0.infDist_mid_sq_le`).
* **Minimizers.** A continuous function that is convex at midpoints attains its infimum on a
  nonempty bounded closed convex set (`Cslib.CAT0.exists_isMinOn_of_midConvex`). Nested nonempty
  closed convex sublevel sets have a common point: the nearest points of a fixed point on them form
  a Cauchy sequence by the projection inequality. Applied to the sublevel sets at `-n` this shows
  the function is bounded below, and applied to those near the infimum it gives a minimizer.

## Main results

* `Cslib.CAT0.mid_comm`: the midpoint does not depend on the order of the ends.
* `Cslib.CAT0.dist_mid_mid_le`, `Cslib.CAT0.dist_mid_mid_le_add`.
* `Cslib.CAT0.mid_apply`, `Cslib.CAT0.dist_mid_apply_le`.
* `Cslib.CAT0.midConvex_closedBall`, `Cslib.CAT0.midConvex_setOf_dist_apply_le`,
  `Cslib.CAT0.MidConvex.inter`, `Cslib.CAT0.MidConvex.iInter`.
* `Cslib.CAT0.infDist_mid_sq_le`.
* `Cslib.CAT0.exists_isMinOn_of_midConvex`.

## References

* [M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*][BridsonHaefliger1999]
-/

public section

open Filter Topology Metric

namespace Cslib.CAT0

variable {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y]

/-! ### Midpoints -/

/-- The midpoint does not depend on the order of the ends. -/
theorem mid_comm (x v : Y) : mid x v = mid v x :=
  eq_mid_of_dist (x := v) (v := x) (by rw [dist_comm, dist_mid_right, dist_comm])
    (by rw [dist_comm, dist_mid_left, dist_comm])

/-- **Midpoints of two sides.** The midpoints of `[a, b]` and `[a, c]` are at most `|bc| / 2`
apart. -/
theorem dist_mid_mid_le (a b c : Y) : dist (mid a b) (mid a c) ≤ dist b c / 2 := by
  have h1 := dist_mid_sq_le a b (mid a c)
  have h2 := dist_mid_sq_le a c b
  have h3 : dist (mid a c) a = dist a c / 2 := by rw [dist_comm]; exact dist_mid_left a c
  rw [h3, dist_comm (mid a c) b] at h1
  rw [dist_comm b a] at h2
  have h4 : dist (mid a b) (mid a c) ^ 2 ≤ (dist b c / 2) ^ 2 := by
    rw [dist_comm]
    nlinarith
  exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 h4

/-- **Busemann convexity at midpoints.** The midpoints of `[x, y]` and `[x', y']` are at most the
mean of `|xx'|` and `|yy'|` apart. -/
theorem dist_mid_mid_le_add (x y x' y' : Y) :
    dist (mid x y) (mid x' y') ≤ (dist x x' + dist y y') / 2 := by
  have h1 := dist_mid_mid_le x y y'
  have h2 := dist_mid_mid_le y' x x'
  rw [← mid_comm x y', ← mid_comm x' y'] at h2
  linarith [dist_triangle (mid x y) (mid x y') (mid x' y')]

/-- An isometry maps midpoints to midpoints. -/
theorem mid_apply {T : Y → Y} (hT : Isometry T) (x v : Y) : T (mid x v) = mid (T x) (T v) :=
  eq_mid_of_dist (by rw [hT.dist_eq, hT.dist_eq, dist_mid_left])
    (by rw [hT.dist_eq, hT.dist_eq, dist_mid_right])

/-- **Displacement is convex at midpoints.** -/
theorem dist_mid_apply_le {T : Y → Y} (hT : Isometry T) (x v : Y) :
    dist (mid x v) (T (mid x v)) ≤ (dist x (T x) + dist v (T v)) / 2 := by
  rw [mid_apply hT]
  exact dist_mid_mid_le_add x v (T x) (T v)

/-! ### Convex sets -/

theorem MidConvex.inter {F G : Set Y} (hF : MidConvex F) (hG : MidConvex G) :
    MidConvex (F ∩ G) :=
  fun x hx v hv => ⟨hF x hx.1 v hv.1, hG x hx.2 v hv.2⟩

theorem MidConvex.iInter {ι : Sort*} {F : ι → Set Y} (hF : ∀ i, MidConvex (F i)) :
    MidConvex (⋂ i, F i) := fun x hx v hv =>
  Set.mem_iInter.2 fun i => hF i x (Set.mem_iInter.1 hx i) v (Set.mem_iInter.1 hv i)

/-- Closed balls are convex. -/
theorem midConvex_closedBall (p : Y) (ρ : ℝ) : MidConvex (closedBall p ρ) := by
  intro x hx v hv
  rw [mem_closedBall, dist_comm] at hx hv ⊢
  have h := dist_mid_sq_le x v p
  have hρ : 0 ≤ ρ := dist_nonneg.trans hx
  have hx2 : dist p x ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ dist_nonneg hx 2
  have hv2 : dist p v ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ dist_nonneg hv 2
  have : dist p (mid x v) ^ 2 ≤ ρ ^ 2 := by nlinarith [sq_nonneg (dist x v)]
  exact (pow_le_pow_iff_left₀ dist_nonneg hρ two_ne_zero).1 this

/-- The points displaced at most `s` by an isometry form a convex set. -/
theorem midConvex_setOf_dist_apply_le {T : Y → Y} (hT : Isometry T) (s : ℝ) :
    MidConvex {x | dist x (T x) ≤ s} := by
  intro x hx v hv
  have := dist_mid_apply_le hT x v
  have hx' : dist x (T x) ≤ s := hx
  have hv' : dist v (T v) ≤ s := hv
  change dist (mid x v) (T (mid x v)) ≤ s
  linarith

/-- The squared distance to a nonempty convex set is convex at midpoints. -/
theorem infDist_mid_sq_le {K : Set Y} (hK : MidConvex K) (hne : K.Nonempty) (x v : Y) :
    infDist (mid x v) K ^ 2 ≤ (infDist x K ^ 2 + infDist v K ^ 2) / 2 := by
  -- The distance itself is convex at midpoints: compare with the midpoints of points of `K`.
  have h : infDist (mid x v) K ≤ (infDist x K + infDist v K) / 2 := by
    have hv : ∀ p ∈ K, 2 * infDist (mid x v) K - dist x p ≤ infDist v K := fun p hp =>
      (le_infDist hne).2 fun p' hp' => by
        linarith [infDist_le_dist_of_mem (x := mid x v) (hK p hp p' hp'),
          dist_mid_mid_le_add x v p p']
    have hx : 2 * infDist (mid x v) K - infDist v K ≤ infDist x K :=
      (le_infDist hne).2 fun p hp => by linarith [hv p hp]
    linarith
  have h0 := infDist_nonneg (x := mid x v) (s := K)
  nlinarith [sq_nonneg (infDist x K - infDist v K)]

/-! ### Minimizers -/

/-- Nested nonempty closed convex sets, the first of them bounded, have a common point: the nearest
points of a fixed point on them form a Cauchy sequence by the projection inequality. -/
private theorem exists_forall_mem_of_antitone {S : ℕ → Set Y} (hSanti : Antitone S)
    (hSne : ∀ n, (S n).Nonempty) (hSc : ∀ n, IsClosed (S n)) (hSconv : ∀ n, MidConvex (S n))
    (hbdd : Bornology.IsBounded (S 0)) : ∃ o, ∀ n, o ∈ S n := by
  obtain ⟨x₀, hx₀⟩ := hSne 0
  choose π hπS hπnear hπproj using fun n => exists_proj (S n) (hSc n) (hSne n) (hSconv n) x₀
  set a : ℕ → ℝ := fun n => dist x₀ (π n) ^ 2
  have hgap {n m : ℕ} (h : n ≤ m) : dist (π n) (π m) ^ 2 ≤ a m - a n := by
    have := hπproj n (π m) (hSanti h (hπS m))
    simp only [a]
    linarith
  have ha : Monotone a := fun n m h => by linarith [hgap h, sq_nonneg (dist (π n) (π m))]
  obtain ⟨R, hR⟩ := isBounded_iff.1 hbdd
  have habove : BddAbove (Set.range a) := ⟨R ^ 2, by
    rintro _ ⟨n, rfl⟩
    exact pow_le_pow_left₀ dist_nonneg (hR hx₀ (hSanti (Nat.zero_le n) (hπS n))) 2⟩
  have hlim := tendsto_atTop_ciSup ha habove
  have hcauchy : CauchySeq π := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := (hlim.eventually (lt_mem_nhds (show (⨆ n, a n) - ε ^ 2 < ⨆ n, a n by
      nlinarith))).exists_forall_of_atTop
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hgap hn
    have h2 : a n ≤ ⨆ n, a n := le_ciSup habove n
    have h3 := hN N le_rfl
    have h4 : dist (π n) (π N) ^ 2 < ε ^ 2 := by rw [dist_comm]; linarith
    exact (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 h4
  obtain ⟨o, ho⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨o, fun n =>
    (hSc n).mem_of_tendsto ho (eventually_atTop.2 ⟨n, fun m hm => hSanti hm (hπS m)⟩)⟩

/-- **Minimizers.** A continuous function that is convex at midpoints attains its infimum on a
nonempty bounded closed convex set. -/
theorem exists_isMinOn_of_midConvex {C : Set Y} (hC : IsClosed C) (hne : C.Nonempty)
    (hconv : MidConvex C) (hbdd : Bornology.IsBounded C) {f : Y → ℝ} (hf : Continuous f)
    (hfconv : ∀ x ∈ C, ∀ v ∈ C, f (mid x v) ≤ (f x + f v) / 2) :
    ∃ o ∈ C, IsMinOn f C o := by
  -- The sublevel sets `{w ∈ C | f w ≤ b n}` for a decreasing sequence `b`, when nonempty, have a
  -- common point.
  have key (b : ℕ → ℝ) (hb : Antitone b) (hne : ∀ n, ∃ w ∈ C, f w ≤ b n) :
      ∃ o ∈ C, ∀ n, f o ≤ b n := by
    obtain ⟨o, ho⟩ := exists_forall_mem_of_antitone (S := fun n => {w | w ∈ C ∧ f w ≤ b n})
      (fun n m hnm w hw => ⟨hw.1, hw.2.trans (hb hnm)⟩) (fun n => hne n)
      (fun n => hC.inter (isClosed_le hf continuous_const))
      (fun n x hx v hv => ⟨hconv x hx.1 v hv.1, (hfconv x hx.1 v hv.1).trans
        (by linarith [hx.2, hv.2])⟩) (hbdd.subset fun _ hw => hw.1)
    exact ⟨o, (ho 0).1, fun n => (ho n).2⟩
  -- `f` is bounded below on `C`: otherwise some point would have `f ≤ -n` for every `n`.
  have hfbdd : BddBelow (f '' C) := by
    by_contra h
    obtain ⟨o, -, ho⟩ := key (fun n => -(n : ℝ)) (fun n m hnm => by simpa using hnm) fun n => by
      obtain ⟨_, ⟨w, hw, rfl⟩, hlt⟩ := not_bddBelow_iff.1 h (-(n : ℝ))
      exact ⟨w, hw, hlt.le⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (-f o)
    linarith [ho n]
  set I := sInf (f '' C)
  obtain ⟨o, hoC, ho⟩ := key (fun n => I + 1 / (n + 1))
    (fun n m hnm => by simp only; gcongr) fun n => by
      obtain ⟨_, ⟨w, hw, rfl⟩, hlt⟩ := Real.lt_sInf_add_pos (hne.image f)
        (Nat.one_div_pos_of_nat (n := n))
      exact ⟨w, hw, hlt.le⟩
  have hto : Tendsto (fun n : ℕ => I + 1 / ((n : ℝ) + 1)) atTop (𝓝 I) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add I
  exact ⟨o, hoC, fun y hy => (ge_of_tendsto' hto ho).trans (csInf_le hfbdd ⟨y, hy, rfl⟩)⟩

end Cslib.CAT0
