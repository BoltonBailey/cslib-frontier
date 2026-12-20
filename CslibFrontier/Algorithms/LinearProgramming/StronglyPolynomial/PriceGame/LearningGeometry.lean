/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.FinEnum
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Rat.Floor
import Batteries.Data.Vector.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Learning Geometry and Adaptive Cell Representatives for the Price Game

This module formalizes the price-comparison cell geometry, integer difference-constraint
compilation, materialized Floyd–Warshall shortest paths, centered cell representatives,
per-feature threshold cell enumeration, adaptive width-contraction charge bounds, and finite
rational expert generation for Section 7 of [OpenAI2026StronglyPolynomialLP].

## Main definitions

All declarations below are placed under namespace
`Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame`:

* `Learning.tightenedCut`, `Learning.potential`, `Learning.representative`:
  tightened rational cuts for integral features and the averaged shortest-path representative.
* `Learning.Observation`, `Learning.addObservations`, `Learning.boxBounds`:
  compilation of three-way comparison observations into integer difference-constraint bounds.
* `Learning.Paths.distance`, `Learning.Paths.compute`:
  abstract and materialized Floyd–Warshall all-pairs shortest-path tables over `Fin n`.
* `Learning.cellTable`, `Learning.cellRepresentative`:
  feasibility test and centered rational representative of a tightened observation cell.
* `Learning.Cells.encode`, `Learning.Cells.decode`, `Learning.Cells.enumerate`:
  predecessor encoding of threshold comparison patterns and product cell enumeration.
* `Learning.Count.chargeCount`, `Learning.featureWidth`:
  adaptive charge counting and integer feature widths across nested cells.
* `Learning.Experts.generate`, `Learning.Selections.selected`:
  explicit rational expert list generation and hidden-assignment representative selection.

## Main results

* `Learning.representative_feature_margin`, `Learning.exceptional_width`:
  the `(p + 1)`-margin inequality and geometric width contraction on any disagreement.
* `Learning.Paths.feasible_iff_diagonal`, `Learning.Paths.compute_correct`:
  difference-constraint feasibility via nonnegative diagonal distances and materialized table
  correctness.
* `Learning.cellTable_iff_integer`, `Learning.feature_range`:
  exact equivalence with integer points in the box and attainment of extremal feature differences.
* `Learning.Count.exceptional_trials_le`, `Learning.adaptive_exception_bound`,
  `Learning.Selections.number_of_changes`:
  logarithmic bound on the total number of adaptive disagreements across all skeletons and features.
* `Learning.Experts.generated_sound`, `Learning.Experts.generated_complete`,
  `Learning.Experts.length_generate_le_active`:
  soundness, completeness, and active-feature size bound for generated rational experts.

## References

* [OpenAI, *Strongly polynomial linear programming*][OpenAI2026StronglyPolynomialLP], Section 7
* Adapted from openai/math at revision `d8a83e95f2784780115951f4e26343f0de305676`, modules
  `OAI.Optimization.LinearProgramming.PriceGame.{Learning,LearningConstraints,LearningPaths}`,
  `OAI.Optimization.LinearProgramming.PriceGame.{LearningRepresentatives,LearningCells}`,
  `OAI.Optimization.LinearProgramming.PriceGame.{LearningCount,LearningAdaptive}`, and
  `OAI.Optimization.LinearProgramming.PriceGame.{LearningExperts,LearningSelections}`
-/

public section

namespace Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame

namespace Learning

open Finset

/-! ## Representatives of price-comparison cells -/

/-- The closed rational constraint for a comparison of an integral feature. -/
@[expose] def tightenedCut (side : Ordering) (θ x : ℚ) : Prop :=
  match side with
  | .lt => x ≤ (⌈θ⌉ - 1 : ℤ)
  | .eq => x = θ ∧ θ = (⌊θ⌋ : ℤ)
  | .gt => (⌊θ⌋ + 1 : ℤ) ≤ x

/-- Any rational value satisfying `tightenedCut side θ x` has comparison `side` against `θ`. -/
theorem tightenedCut_sound (side : Ordering) (θ x : ℚ) (hx : tightenedCut side θ x) :
    compare x θ = side := by
  cases side with
  | lt => exact compare_lt_iff_lt.mpr (lt_of_le_of_lt hx (Int.lt_ceil.mp (by omega)))
  | eq => exact compare_eq_iff_eq.mpr hx.1
  | gt => exact compare_gt_iff_gt.mpr (lt_of_lt_of_le (Int.floor_lt.mp (by omega)) hx)

/-- For integer values, `tightenedCut` is equivalent to the exact three-way comparison. -/
theorem tightenedCut_int_iff (side : Ordering) (θ : ℚ) (x : ℤ) :
    tightenedCut side θ (x : ℚ) ↔ compare (x : ℚ) θ = side := by
  refine ⟨tightenedCut_sound _ _ _, fun h => ?_⟩
  cases side with
  | lt =>
    have := Int.lt_ceil.mpr (compare_lt_iff_lt.mp h)
    dsimp [tightenedCut]
    exact_mod_cast (show x ≤ ⌈θ⌉ - 1 by omega)
  | eq =>
    have he := compare_eq_iff_eq.mp h
    simp [tightenedCut, ← he]
  | gt =>
    have := Int.floor_lt.mpr (compare_gt_iff_gt.mp h)
    dsimp [tightenedCut]
    exact_mod_cast (show ⌊θ⌋ + 1 ≤ x by omega)

/-- Rounding potentials down preserves every integer difference bound. -/
theorem floor_difference {x y : ℝ} {c : ℤ} (h : y - x ≤ c) :
    ⌊y⌋ - ⌊x⌋ ≤ c := by
  have hm := Int.floor_le_floor (show y ≤ x + c by linarith)
  rw [Int.floor_add_intCast] at hm
  omega

/-- An anchored integer difference-constraint system has a real solution iff it has an integer
solution. -/
theorem real_feasible_iff_integer {ι : Type*} (anchor : ι) (arcs : ι → ι → ℤ → Prop) :
    (∃ x : ι → ℝ, x anchor = 0 ∧ ∀ i j c, arcs i j c → x j - x i ≤ c) ↔
      ∃ v : ι → ℤ, v anchor = 0 ∧ ∀ i j c, arcs i j c → v j - v i ≤ c :=
  ⟨fun ⟨x, hx, h⟩ => ⟨fun i => ⌊x i⌋, by simp [hx],
     fun i j c hArc => floor_difference (h i j c hArc)⟩,
   fun ⟨v, hv, h⟩ => ⟨fun i => (v i : ℝ), by simp [hv], fun i j c hArc => by
     dsimp only
     exact_mod_cast h i j c hArc⟩⟩

/-- The shortest-path potential from `s`, normalized at the dummy vertex `a`. -/
@[expose] def potential {ι : Type*} (d : ι → ι → ℤ) (a s i : ι) : ℤ := d s i - d s a

/-- Average of the integer potentials from each source. -/
@[expose] def representative {p : ℕ} (d : Fin (p + 1) → Fin (p + 1) → ℤ)
    (a i : Fin (p + 1)) : ℚ :=
  (∑ s, (potential d a s i : ℚ)) / (p + 1 : ℕ)

section Distances

variable {p : ℕ} {d : Fin (p + 1) → Fin (p + 1) → ℤ}

/-- The difference of two normalized potentials cancels the anchor offset. -/
theorem potential_difference (a i j s : Fin (p + 1)) :
    potential d a s i - potential d a s j = d s i - d s j :=
  sub_sub_sub_cancel_right (d s i) (d s j) (d s a)

/-- Under the triangle inequality, every source potential difference lies between `-d i j` and
`d j i`. -/
theorem potential_bounds (hTri : ∀ s i j, d s j ≤ d s i + d i j) (a i j s : Fin (p + 1)) :
    -(d i j) ≤ potential d a s i - potential d a s j ∧
    potential d a s i - potential d a s j ≤ d j i := by
  rw [potential_difference]
  constructor <;> linarith [hTri s i j, hTri s j i]

/-- With zero diagonal distances, sources `i` and `j` attain the two extreme differences. -/
theorem potential_extremes (hDiag : ∀ i, d i i = 0) (a i j : Fin (p + 1)) :
    potential d a i i - potential d a i j = -(d i j) ∧
    potential d a j i - potential d a j j = d j i := by
  simp [potential_difference, hDiag]

/-- The averaged representative vanishes at the anchor vertex `a`. -/
@[simp, scoped grind =]
theorem representative_anchor (a : Fin (p + 1)) : representative d a a = 0 := by
  simp [representative, potential]

/-- Feature differences of the representative equal the average of source-potential differences. -/
theorem representative_difference (a i j : Fin (p + 1)) :
    representative d a i - representative d a j =
      (∑ s, ((potential d a s i - potential d a s j : ℤ) : ℚ)) / (p + 1 : ℕ) := by
  simp [representative, Int.cast_sub, sum_sub_distrib, sub_div]

/-- Each extreme occurs at least once among the summands of the average. -/
theorem average_extremes (f : Fin (p + 1) → ℚ) (l u : ℚ)
    (h : ∀ s, l ≤ f s ∧ f s ≤ u) {i j : Fin (p + 1)} (hi : f i = l) (hj : f j = u) :
    (u - l) / (p + 1 : ℕ) ≤ (∑ s, f s) / (p + 1 : ℕ) - l ∧
    (u - l) / (p + 1 : ℕ) ≤ u - (∑ s, f s) / (p + 1 : ℕ) := by
  have hL := single_le_sum (f := fun s => f s - l)
    (fun s (_ : s ∈ (univ : Finset (Fin (p + 1)))) => sub_nonneg.mpr (h s).1) (mem_univ j)
  have hU := single_le_sum (f := fun s => u - f s)
    (fun s (_ : s ∈ (univ : Finset (Fin (p + 1)))) => sub_nonneg.mpr (h s).2) (mem_univ i)
  simp only [hj, hi, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hL hU
  have hp : 0 < ((p + 1 : ℕ) : ℚ) := by positivity
  constructor <;> field_simp <;> nlinarith

/-- The feature-margin inequality (7.1) of [OpenAI2026StronglyPolynomialLP]. -/
theorem representative_feature_margin
    (hDiag : ∀ i, d i i = 0) (hTri : ∀ s i j, d s j ≤ d s i + d i j)
    (a i j : Fin (p + 1)) :
    ((d j i : ℚ) - -(d i j : ℚ)) / (p + 1 : ℕ) ≤
      min ((representative d a i - representative d a j) - -(d i j : ℚ))
        ((d j i : ℚ) - (representative d a i - representative d a j)) := by
  let f (s : Fin (p + 1)) : ℚ := (potential d a s i - potential d a s j : ℤ)
  have bounds (s) : -(d i j : ℚ) ≤ f s ∧ f s ≤ (d j i : ℚ) := by
    obtain ⟨h1, h2⟩ := potential_bounds hTri a i j s
    dsimp only [f]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  obtain ⟨hl, hj⟩ := potential_extremes hDiag a i j
  have havg := average_extremes f _ _ bounds
    (by
      dsimp only [f]
      exact_mod_cast hl)
    (by
      dsimp only [f]
      exact_mod_cast hj)
  simpa only [representative_difference] using le_min havg.1 havg.2

end Distances

/-- Disagreement shrinks the range of a feature even when one reported comparison is a tie. -/
theorem exceptional_width {l u l' u' center truth θ k : ℚ}
    (hull : l ≤ l' ∧ l' ≤ u' ∧ u' ≤ u) (hk : 1 ≤ k)
    (margin : (u - l) / k ≤ min (center - l) (u - center))
    (hl : compare l' θ = compare truth θ) (hu : compare u' θ = compare truth θ)
    (different : compare center θ ≠ compare truth θ) :
    u' - l' ≤ (1 - 1 / k) * (u - l) := by
  have low := margin.trans (min_le_left _ _)
  have high := margin.trans (min_le_right _ _)
  have hr : (1 - 1 / k) * (u - l) = (u - l) - (u - l) / k := by ring
  cases h : compare truth θ with
  | lt =>
    have := compare_lt_iff_lt.mp (hu.trans h)
    have : θ ≤ center := le_of_not_gt fun hc => different ((compare_lt_iff_lt.mpr hc).trans h.symm)
    linarith [hull.1]
  | eq =>
    rw [compare_eq_iff_eq.mp (hl.trans h), compare_eq_iff_eq.mp (hu.trans h), sub_self]
    exact mul_nonneg (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hk)) (by linarith)
  | gt =>
    have := compare_gt_iff_gt.mp (hl.trans h)
    have : center ≤ θ := le_of_not_gt fun hc => different ((compare_gt_iff_gt.mpr hc).trans h.symm)
    linarith [hull.2.2]

/-! ## Compiling observations to integer difference constraints -/

/-- The inequality stored at `(i, j)` is `v j - v i ≤ d i j`. -/
abbrev Bounds (n : ℕ) := Fin n → Fin n → ℤ

/-- The three-way comparison for one observed feature `v i - v j`. -/
structure Observation (n : ℕ) where
  /-- Minuend coordinate of the compared difference `v i - v j`. -/
  i : Fin n
  /-- Subtrahend coordinate of the compared difference `v i - v j`. -/
  j : Fin n
  /-- Rational comparison threshold. -/
  threshold : ℚ
  /-- Observed comparison outcome against `threshold`. -/
  side : Ordering
  deriving DecidableEq

/-- A rational vector `v` satisfies every pairwise difference bound stored in `d`. -/
@[expose] def respects {n : ℕ} (d : Bounds n) (v : Fin n → ℚ) : Prop :=
  ∀ i j, v j - v i ≤ (d i j : ℚ)

/-- A rational vector `v` satisfies the tightened closed rational cut of observation `o`. -/
@[expose] def accepts {n : ℕ} (o : Observation n) (v : Fin n → ℚ) : Prop :=
  tightenedCut o.side o.threshold (v o.i - v o.j)

/-- A rational vector `v` matches the exact three-way comparison recorded in observation `o`. -/
@[expose] def realizes {n : ℕ} (o : Observation n) (v : Fin n → ℚ) : Prop :=
  compare (v o.i - v o.j) o.threshold = o.side

/-- Accepting the tightened cut of `o` implies realizing the exact comparison `o`. -/
theorem accepts_sound {n : ℕ} {o : Observation n} {v : Fin n → ℚ} (h : accepts o v) :
    realizes o v := tightenedCut_sound _ _ _ h

/-- For integer assignments, `accepts` and `realizes` coincide on every observation. -/
theorem accepts_integer {n : ℕ} (o : Observation n) (v : Fin n → ℤ) :
    accepts o (fun i => (v i : ℚ)) ↔ realizes o (fun i => (v i : ℚ)) := by
  simpa [accepts, realizes, Int.cast_sub] using
    tightenedCut_int_iff o.side o.threshold (v o.i - v o.j)

/-- Intersect one directed inequality with the system. -/
@[expose] def tightenArc {n : ℕ} (d : Bounds n) (i j : Fin n) (c : ℤ) : Bounds n :=
  fun s t => if s = i ∧ t = j then min (d s t) c else d s t

/-- Tightening arc `(i, j)` to `c` adjoins the constraint `v j - v i ≤ c`. -/
theorem respects_tightenArc {n : ℕ} (d : Bounds n) (v : Fin n → ℚ) (i j : Fin n) (c : ℤ) :
    respects (tightenArc d i j c) v ↔ respects d v ∧ v j - v i ≤ c := by
  refine ⟨fun h => ⟨fun s t => (h s t).trans (by
    exact_mod_cast (show tightenArc d i j c s t ≤ d s t by
      by_cases hs : s = i ∧ t = j <;> simp [tightenArc, hs])),
    (h i j).trans (by exact_mod_cast (by simp [tightenArc] : tightenArc d i j c i j ≤ c))⟩,
    fun ⟨h, hc⟩ s t => ?_⟩
  by_cases heq : s = i ∧ t = j
  · obtain ⟨rfl, rfl⟩ := heq
    simpa [tightenArc, Int.cast_min] using le_min (h s t) hc
  · simpa [tightenArc, heq] using h s t

/-- An equality to a fractional threshold discards the candidate cell. -/
@[expose] def addObservation {n : ℕ} (d : Bounds n) (o : Observation n) : Option (Bounds n) :=
  match o.side with
  | .lt => some (tightenArc d o.j o.i (⌈o.threshold⌉ - 1))
  | .gt => some (tightenArc d o.i o.j (-(⌊o.threshold⌋ + 1)))
  | .eq => if o.threshold = (⌊o.threshold⌋ : ℤ) then
      some (tightenArc (tightenArc d o.j o.i ⌊o.threshold⌋) o.i o.j (-⌊o.threshold⌋))
    else none

/-- An optional compiled bound system accepts `v` when it is `some d` and `v` respects `d`. -/
@[expose] def representedBy {n : ℕ} (result : Option (Bounds n)) (v : Fin n → ℚ) : Prop :=
  ∃ d, result = some d ∧ respects d v

/-- Membership in a compiled system `some d` reduces to `respects d`. -/
@[simp, scoped grind =]
theorem representedBy_some {n : ℕ} (d : Bounds n) (v : Fin n → ℚ) :
    representedBy (some d) v ↔ respects d v := by simp [representedBy]

/-- A discarded bound system `none` represents no vector. -/
@[simp]
theorem representedBy_none {n : ℕ} (v : Fin n → ℚ) : ¬ representedBy none v := by
  simp [representedBy]

/-- Adding a single observation intersects the feasible set with its tightened cut. -/
theorem addObservation_spec {n : ℕ} (d : Bounds n) (v : Fin n → ℚ) (o : Observation n) :
    representedBy (addObservation d o) v ↔ respects d v ∧ accepts o v := by
  obtain ⟨i, j, θ, side⟩ := o
  cases side with
  | lt => simp [addObservation, accepts, tightenedCut, respects_tightenArc]
  | gt =>
    simp only [addObservation, representedBy_some, respects_tightenArc, accepts, tightenedCut,
      Int.cast_neg, and_congr_right_iff]
    exact fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
  | eq =>
    simp only [addObservation, accepts, tightenedCut]
    split
    next hi =>
      rw [representedBy_some, respects_tightenArc, respects_tightenArc, Int.cast_neg]
      exact ⟨fun ⟨⟨h, hu⟩, hl⟩ => ⟨h, by linarith, hi⟩,
        fun ⟨h, he, _⟩ => ⟨⟨h, by linarith⟩, by linarith⟩⟩
    next hi => simp [hi]

/-- Apply the observations sequentially, retaining only the strongest arc on each pair. -/
@[expose] def addObservations {n : ℕ} : List (Observation n) → Bounds n → Option (Bounds n)
  | [], d => some d
  | o :: os, d => (addObservation d o).bind (addObservations os)

/-- Compiling a list of observations intersects the initial bounds with every tightened cut. -/
theorem addObservations_spec {n : ℕ} (os : List (Observation n)) (d : Bounds n)
    (v : Fin n → ℚ) :
    representedBy (addObservations os d) v ↔ respects d v ∧ ∀ o ∈ os, accepts o v := by
  induction os generalizing d with
  | nil => simp [addObservations]
  | cons o os ih =>
    have h := addObservation_spec d v o
    cases he : addObservation d o with
    | none =>
      rw [he] at h
      rw [addObservations, he]
      exact iff_of_false (representedBy_none v) fun ⟨hd, hall⟩ =>
        representedBy_none v (h.mpr ⟨hd, hall o (by simp)⟩)
    | some e =>
      simp only [he, representedBy_some] at h
      simp [addObservations, he, ih, h, and_assoc]

/-- Original integer box lower bound, with dummy vertex `a` fixed at zero. -/
@[expose] def boxLower {n : ℕ} (a i : Fin n) : ℤ := if i = a then 0 else 1

/-- Original integer box upper bound, with dummy vertex `a` fixed at zero. -/
@[expose] def boxUpper {n : ℕ} (R : ℕ) (a i : Fin n) : ℤ := if i = a then 0 else (R : ℤ) + 1

/-- Difference-constraint encoding of the anchored integer box `[boxLower a i, boxUpper R a i]`. -/
@[expose] def boxBounds {n : ℕ} (R : ℕ) (a : Fin n) : Bounds n :=
  fun s t => if s = t then 0 else boxUpper R a t - boxLower a s

/-- For vectors normalized at `v a = 0`, `boxBounds R a` is equivalent to the coordinate box. -/
theorem boxBounds_spec {n : ℕ} (R : ℕ) (a : Fin n) (v : Fin n → ℚ) (ha : v a = 0) :
    respects (boxBounds R a) v ↔
      ∀ i, (boxLower a i : ℚ) ≤ v i ∧ v i ≤ (boxUpper R a i : ℚ) := by
  refine ⟨fun h i => ?_, fun h i j => ?_⟩
  · by_cases hi : i = a
    · subst i
      simp [boxLower, boxUpper, ha]
    · have lower := h i a
      have upper := h a i
      simp only [boxBounds, boxLower, boxUpper, hi, Ne.symm hi, ↓reduceIte, ha] at lower upper ⊢
      push_cast at lower upper ⊢
      exact ⟨by linarith, by linarith⟩
  · by_cases hij : i = j
    · subst j
      simp [boxBounds]
    · simp only [boxBounds, hij, ↓reduceIte, Int.cast_sub]
      linarith [(h i).1, (h j).2]

/-! ## Integer difference constraints and Floyd–Warshall shortest paths -/

namespace Paths

/-- Pairwise directed integer edge costs, where `c i j` bounds `v j - v i`. -/
abbrev Costs (ι : Type*) := ι → ι → ℤ

/-- One Floyd–Warshall relaxation pass through pivot vertex `k`. -/
@[expose] def relax {ι : Type*} (k : ι) (d : Costs ι) : Costs ι :=
  fun i j => min (d i j) (d i k + d k j)

/-- Sequential Floyd–Warshall relaxation over a list of pivot vertices. -/
@[expose] def sweep {ι : Type*} : List ι → Costs ι → Costs ι
  | [], d => d
  | k :: ks, d => sweep ks (relax k d)

/-- Relaxing along any list of pivots never increases any entry. -/
theorem sweep_le {ι : Type*} (ks : List ι) (d : Costs ι) (i j : ι) :
    sweep ks d i j ≤ d i j := by
  induction ks generalizing d with
  | nil => exact le_rfl
  | cons k ks ih => exact (ih (relax k d)).trans (min_le_left _ _)

/-- The triangle inequality holds at intermediate vertex `k`. -/
@[expose] def TriangleAt {ι : Type*} (d : Costs ι) (k : ι) : Prop :=
  ∀ i j, d i j ≤ d i k + d k j

private theorem relax_at_pivot {ι : Type*} (k : ι) (d : Costs ι)
    (hk : 0 ≤ d k k) : TriangleAt (relax k d) k := fun i j => by
  simpa only [relax, min_eq_left (show d i k ≤ d i k + d k k by omega),
    min_eq_left (show d k j ≤ d k k + d k j by omega)] using min_le_right (d i j) (d i k + d k j)

private theorem relax_preserves_triangle {ι : Type*} (p k : ι) (d : Costs ι)
    (hp : 0 ≤ d p p) (ht : TriangleAt d k) : TriangleAt (relax p d) k := fun i j => by
  have := ht i j
  have := ht i p
  have := ht p j
  have := ht p p
  simp only [relax, min_def]
  split_ifs <;> omega

private theorem sweep_preserves_triangle {ι : Type*} (ks : List ι) (d : Costs ι)
    (k : ι) (hs : ∀ i, 0 ≤ sweep ks d i i) (ht : TriangleAt d k) :
    TriangleAt (sweep ks d) k := by
  induction ks generalizing d with
  | nil => exact ht
  | cons p ks ih =>
    exact ih (relax p d) hs
      (relax_preserves_triangle p k d ((hs p).trans (sweep_le (p :: ks) d p p)) ht)

/-- When all diagonal entries remain nonnegative, `sweep ks d` satisfies the triangle inequality
at every visited pivot `k ∈ ks`. -/
theorem sweep_triangle {ι : Type*} (ks : List ι) (d : Costs ι) (k : ι)
    (hk : k ∈ ks) (hs : ∀ i, 0 ≤ sweep ks d i i) : TriangleAt (sweep ks d) k := by
  induction ks generalizing d with
  | nil => simp at hk
  | cons p ks ih =>
    rcases List.mem_cons.mp hk with rfl | hk
    · exact sweep_preserves_triangle ks (relax k d) k hs
        (relax_at_pivot k d ((hs k).trans (sweep_le (k :: ks) d k k)))
    · exact ih (relax p d) hk hs

/-- Include each empty walk by capping diagonal costs at zero. -/
@[expose] def initial {ι : Type*} [DecidableEq ι] (c : Costs ι) : Costs ι :=
  fun i j => if i = j then min 0 (c i j) else c i j

/-- All-pairs shortest-path distances computed by sweeping over all vertices of `Fin n`. -/
@[expose] def distance {n : ℕ} (c : Costs (Fin n)) : Costs (Fin n) :=
  sweep (List.finRange n) (initial c)

/-- Shortest-path distances never exceed the direct edge costs. -/
theorem distance_le {n : ℕ} (c : Costs (Fin n)) (i j : Fin n) : distance c i j ≤ c i j :=
  (sweep_le ..).trans (by by_cases hij : i = j <;> simp [initial, hij])

/-- Under nonnegative diagonal distances, `distance c` satisfies the triangle inequality. -/
theorem distance_triangle {n : ℕ} (c : Costs (Fin n)) (h : ∀ i, 0 ≤ distance c i i)
    (k i j : Fin n) : distance c i j ≤ distance c i k + distance c k j :=
  sweep_triangle _ _ k (List.mem_finRange _) h i j

/-- Under nonnegative diagonal distances, every diagonal distance is zero. -/
theorem distance_diag {n : ℕ} (c : Costs (Fin n)) (h : ∀ i, 0 ≤ distance c i i) (i : Fin n) :
    distance c i i = 0 :=
  le_antisymm ((sweep_le ..).trans (by simp [initial])) (h i)

/-- A potential in an ordered ring, including both the real polytope and its lattice points. -/
@[expose] def Feasible {ι K : Type*} [Ring K] [LinearOrder K] (c : Costs ι) (v : ι → K) : Prop :=
  ∀ i j, v j - v i ≤ (c i j : K)

private theorem feasible_relax {ι K : Type*} [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    {c : Costs ι} {v : ι → K} (hc : Feasible c v) (k : ι) : Feasible (relax k c) v := fun i j => by
  rw [relax, Int.cast_min, Int.cast_add]
  exact le_min (hc i j) ((show v j - v i = (v k - v i) + (v j - v k) by abel) ▸
    add_le_add (hc i k) (hc k j))

private theorem feasible_sweep {ι K : Type*} [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    (ks : List ι) {c : Costs ι} {v : ι → K} (hc : Feasible c v) : Feasible (sweep ks c) v := by
  induction ks generalizing c with
  | nil => exact hc
  | cons k ks ih => exact ih (feasible_relax hc k)

/-- Every feasible potential for `c` also satisfies all shortest-path distance bounds. -/
theorem feasible_distance {n : ℕ} {K : Type*} [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    {c : Costs (Fin n)} {v : Fin n → K} (hc : Feasible c v) : Feasible (distance c) v :=
  feasible_sweep _ fun i j => by
    by_cases hij : i = j
    · simpa [initial, hij] using hc j j
    · simpa [initial, hij] using hc i j

/-- Existence of any feasible potential implies all diagonal distances are nonnegative. -/
theorem feasible_diagonal {n : ℕ} {K : Type*} [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    {c : Costs (Fin n)} {v : Fin n → K} (hc : Feasible c v) : ∀ i, 0 ≤ distance c i i := fun i =>
  by exact_mod_cast (by simpa using feasible_distance hc i i : (0 : K) ≤ (distance c i i : K))

/-- Shortest-path potential from source `s`, shifted to vanish at `dummy`. -/
@[expose] def potential {n : ℕ} (c : Costs (Fin n)) (dummy s : Fin n) : Fin n → ℤ :=
  fun i => distance c s i - distance c s dummy

/-- When diagonal distances are nonnegative, every source potential is feasible. -/
theorem potential_feasible {n : ℕ} {c : Costs (Fin n)} (h : ∀ i, 0 ≤ distance c i i)
    (dummy s : Fin n) : Feasible c (potential c dummy s) := fun i j => by
  have := distance_triangle c h i s j
  have := distance_le c i j
  simp only [potential, Int.cast_id]
  omega

/-- Every normalized source potential vanishes at `dummy`. -/
@[simp, scoped grind =]
theorem potential_dummy {n : ℕ} (c : Costs (Fin n)) (dummy s : Fin n) :
    potential c dummy s dummy = 0 := by simp [potential]

/-- The source potential from `s` attains the sharp shortest-path distance `distance c s j`. -/
theorem potential_attains {n : ℕ} {c : Costs (Fin n)} (h : ∀ i, 0 ≤ distance c i i)
    (dummy s j : Fin n) : potential c dummy s j - potential c dummy s s = distance c s j := by
  simp [potential, distance_diag c h]

/-- An anchored integer difference system is feasible iff all diagonal distances are
nonnegative. -/
theorem feasible_iff_diagonal {n : ℕ} (c : Costs (Fin n)) (dummy : Fin n) :
    (∃ v : Fin n → ℤ, v dummy = 0 ∧ Feasible c v) ↔ ∀ i, 0 ≤ distance c i i :=
  ⟨fun ⟨_, _, h⟩ => feasible_diagonal h,
   fun h => ⟨_, potential_dummy c dummy dummy, potential_feasible h dummy dummy⟩⟩

/-- Walk costs in the complete directed graph, including the empty walk. -/
inductive Walk {ι : Type*} (c : Costs ι) : ι → ι → ℤ → Prop where
  /-- Empty zero-cost walk from `i` to `i`. -/
  | nil (i) : Walk c i i 0
  /-- Single directed edge from `i` to `j` with cost `c i j`. -/
  | edge (i j) : Walk c i j (c i j)
  /-- Concatenation of two walks summing their costs. -/
  | append {i k j x y} : Walk c i k x → Walk c k j y → Walk c i j (x + y)

private theorem initial_walk {ι : Type*} [DecidableEq ι] (c : Costs ι) (i j : ι) :
    Walk c i j (initial c i j) := by
  by_cases h : i = j
  · subst j
    by_cases h0 : 0 ≤ c i i
    · simpa [initial, min_eq_left h0] using Walk.nil (c := c) i
    · simpa [initial, min_eq_right (le_of_not_ge h0)] using Walk.edge (c := c) i i
  · simpa [initial, h] using Walk.edge (c := c) i j

private theorem sweep_walk {ι : Type*} {c : Costs ι} (ks : List ι) (d : Costs ι)
    (h : ∀ i j, Walk c i j (d i j)) : ∀ i j, Walk c i j (sweep ks d i j) := by
  induction ks generalizing d with
  | nil => exact h
  | cons k ks ih =>
    refine ih (relax k d) fun i j => ?_
    by_cases hle : d i j ≤ d i k + d k j
    · simpa [relax, min_eq_left hle] using h i j
    · simpa [relax, min_eq_right (le_of_not_ge hle)] using (h i k).append (h k j)

/-- Every computed distance entry is realized by an actual walk in the directed graph. -/
theorem distance_walk {n : ℕ} (c : Costs (Fin n)) (i j : Fin n) :
    Walk c i j (distance c i j) := sweep_walk _ _ (initial_walk c) i j

/-- Any feasible integer potential bounds the difference across any walk by its cost. -/
theorem feasible_walk {ι : Type*} {c : Costs ι} {v : ι → ℤ} (hv : Feasible c v)
    {i j : ι} {w : ℤ} (walk : Walk c i j w) : v j - v i ≤ w := by
  induction walk with
  | nil i => simp
  | edge i j => exact hv i j
  | append _ _ h₁ h₂ => omega

/-- With no negative cycles, `distance c i j` is at most the cost of every walk from `i` to `j`. -/
theorem distance_is_shortest {n : ℕ} {c : Costs (Fin n)} (hs : ∀ i, 0 ≤ distance c i i)
    {i j : Fin n} {w : ℤ} (walk : Walk c i j w) : distance c i j ≤ w := by
  rw [← potential_attains hs i i j]
  exact feasible_walk (potential_feasible hs i i) walk

/-- A negative-cost closed walk exists iff some diagonal distance entry is strictly negative. -/
theorem negative_walk_iff {n : ℕ} (c : Costs (Fin n)) :
    (∃ i w, Walk c i i w ∧ w < 0) ↔ ∃ i, distance c i i < 0 :=
  ⟨fun ⟨i, _, hw, hneg⟩ => by
    by_contra! hn
    have := distance_is_shortest hn hw
    have := hn i
    omega,
   fun ⟨i, hi⟩ => ⟨i, _, distance_walk c i i, hi⟩⟩

/-- All intermediate weights have at most one additional magnitude bit per pivot,
even for inconsistent constraints. -/
theorem sweep_abs_le {ι : Type*} (ks : List ι) (d : Costs ι) {B : ℤ}
    (hB : 0 ≤ B) (hd : ∀ i j, |d i j| ≤ B) (i j : ι) :
    |sweep ks d i j| ≤ 2 ^ ks.length * B := by
  induction ks generalizing d B with
  | nil => simpa [sweep] using hd i j
  | cons k ks ih =>
    have hstep (i j) : |relax k d i j| ≤ 2 * B := by
      have := hd i j
      have := hd i k
      have := hd k j
      by_cases hle : d i j ≤ d i k + d k j
      · rw [relax, min_eq_left hle]
        omega
      · rw [relax, min_eq_right (le_of_not_ge hle)]
        exact (abs_add_le _ _).trans (by omega)
    simpa [sweep, pow_succ, mul_assoc] using ih (relax k d) (by omega : 0 ≤ 2 * B) hstep

/-- Anchored integer feasibility is equivalent to anchored real feasibility. -/
theorem exists_integer_iff_real {n : ℕ} (c : Costs (Fin n)) (dummy : Fin n) :
    (∃ v : Fin n → ℤ, v dummy = 0 ∧ Feasible c v) ↔
    (∃ v : Fin n → ℝ, v dummy = 0 ∧ Feasible c v) :=
  ⟨fun ⟨v, hz, hv⟩ => ⟨fun i => (v i : ℝ), by simp [hz], fun i j => by
     dsimp only
     exact_mod_cast hv i j⟩,
   fun ⟨_, _, hv⟩ => (feasible_iff_diagonal c dummy).mpr (feasible_diagonal hv)⟩

/-- The concrete representation materializes every stage. Evaluating a cell can therefore
never cause a prior stage to be recomputed. -/
abbrev Table (n : ℕ) := Vector (Vector ℤ n) n

/-- Materialize a cost function on `Fin n` into an `n × n` integer vector table. -/
@[expose] def tabulate {n : ℕ} (d : Costs (Fin n)) : Table n :=
  Vector.ofFn fun i => Vector.ofFn (d i)

/-- Look up entry `(i, j)` in a materialized table. -/
@[expose] def read {n : ℕ} (a : Table n) (i j : Fin n) : ℤ := (a.get i).get j

/-- Reading an entry from `tabulate d` recovers `d i j`. -/
@[simp, scoped grind =]
theorem read_tabulate {n : ℕ} (d : Costs (Fin n)) (i j : Fin n) :
    read (tabulate d) i j = d i j := by simp [read, tabulate]

/-- Run materialized Floyd–Warshall relaxation over a list of pivot vertices. -/
@[expose] def run {n : ℕ} : List (Fin n) → Table n → Table n
  | [], a => a
  | k :: ks, a => run ks (tabulate (relax k (read a)))

/-- Materialized table relaxation agrees pointwise with abstract `sweep`. -/
@[scoped grind =]
theorem read_run {n : ℕ} (ks : List (Fin n)) (a : Table n) :
    read (run ks a) = sweep ks (read a) := by
  induction ks generalizing a with
  | nil => rfl
  | cons k ks ih => exact (ih _).trans (congrArg (sweep ks) (funext₂ (read_tabulate _)))

/-- Compute the materialized all-pairs shortest-path table for `c`. -/
@[expose] def compute {n : ℕ} (c : Costs (Fin n)) : Table n :=
  run (List.finRange n) (tabulate (initial c))

/-- The materialized shortest-path table `compute c` agrees with `distance c`. -/
@[scoped grind =]
theorem compute_correct {n : ℕ} (c : Costs (Fin n)) : read (compute c) = distance c :=
  (read_run _ _).trans (congrArg (sweep _) (funext₂ (read_tabulate _)))

end Paths

/-! ## Computing a representative or discarding an empty cell -/

/-- The tightened cell of a finite observation list. -/
@[expose] def inCell {n : ℕ} (R : ℕ) (a : Fin n) (os : List (Observation n))
    (v : Fin n → ℚ) : Prop :=
  v a = 0 ∧ (∀ i, (boxLower a i : ℚ) ≤ v i ∧ v i ≤ (boxUpper R a i : ℚ)) ∧
    ∀ o ∈ os, accepts o v

/-- Drop a fractional equality or an infeasible difference-constraint system.
The retained table gives the sharp integral upper bound for *every* difference. -/
@[expose] def cellTable {n : ℕ} (R : ℕ) (a : Fin n) (os : List (Observation n)) :
    Option (Paths.Table n) := do
  let d ← addObservations os (boxBounds R a)
  let t := Paths.compute d
  if ∀ i, 0 ≤ Paths.read t i i then some t else none

/-- Characterization of when `cellTable R a os` succeeds and returns `t`. -/
theorem cellTable_some_iff {n : ℕ} (R : ℕ) (a : Fin n) (os : List (Observation n))
    (t : Paths.Table n) :
    cellTable R a os = some t ↔ ∃ d, addObservations os (boxBounds R a) = some d ∧
      Paths.compute d = t ∧ ∀ i, 0 ≤ Paths.distance d i i := by
  cases h : addObservations os (boxBounds R a) with
  | none => simp [cellTable, h]
  | some d =>
    simp only [cellTable, h, bind, Option.bind_some, Paths.compute_correct, Option.some.injEq,
      exists_eq_left']
    split <;> simp [*]

private theorem inCell_iff_compiled {n : ℕ} {R : ℕ} {a : Fin n} {os : List (Observation n)}
    {d : Bounds n} (hd : addObservations os (boxBounds R a) = some d) (v : Fin n → ℚ) :
    inCell R a os v ↔ v a = 0 ∧ respects d v := by
  have hs := addObservations_spec os (boxBounds R a) v
  rw [hd, representedBy_some] at hs
  exact ⟨fun ⟨ha, hbox, hcuts⟩ => ⟨ha, hs.mpr ⟨(boxBounds_spec R a v ha).mpr hbox, hcuts⟩⟩,
    fun ⟨ha, h⟩ => ⟨ha, (boxBounds_spec R a v ha).mp (hs.mp h).1, (hs.mp h).2⟩⟩

/-- Membership in `inCell R a os` is equivalent to respecting the compiled shortest-path table. -/
theorem inCell_iff_table {n : ℕ} {R : ℕ} {a : Fin n} {os : List (Observation n)}
    {t : Paths.Table n} (ht : cellTable R a os = some t) (v : Fin n → ℚ) :
    inCell R a os v ↔ v a = 0 ∧ respects (Paths.read t) v := by
  obtain ⟨d, hd, rfl, _hdiag⟩ := (cellTable_some_iff _ _ _ _).mp ht
  rw [inCell_iff_compiled hd, Paths.compute_correct]
  exact and_congr_right fun _ => ⟨fun h => Paths.feasible_distance h,
    fun h i j => (h i j).trans (by exact_mod_cast Paths.distance_le d i j)⟩

/-- Every integral point with the observed three-way comparisons survives the compilation. -/
theorem cellTable_iff_integer {n : ℕ} (R : ℕ) (a : Fin n) (os : List (Observation n)) :
    (∃ t, cellTable R a os = some t) ↔
    ∃ v : Fin n → ℤ, v a = 0 ∧ (∀ i, boxLower a i ≤ v i ∧ v i ≤ boxUpper R a i) ∧
      ∀ o ∈ os, realizes o (fun i => (v i : ℚ)) := by
  refine ⟨fun ⟨t, ht⟩ => ?_, fun ⟨v, ha, hbox, hcuts⟩ => ?_⟩
  · obtain ⟨d, hd, _, hdiag⟩ := (cellTable_some_iff _ _ _ _).mp ht
    obtain ⟨v, ha, hv⟩ := (Paths.feasible_iff_diagonal d a).mpr hdiag
    have hc := (inCell_iff_compiled hd (fun i => (v i : ℚ))).mpr
      ⟨by simp [ha], fun i j => by
        dsimp only
        exact_mod_cast hv i j⟩
    exact ⟨v, ha, fun i => by
      have hi := hc.2.1 i
      dsimp only at hi
      exact_mod_cast hi,
      fun o ho => accepts_sound (hc.2.2 o ho)⟩
  · have hb : respects (boxBounds R a) (fun i => (v i : ℚ)) :=
      (boxBounds_spec R a _ (by simp [ha])).mpr fun i => by exact_mod_cast hbox i
    obtain ⟨d, hd, hv⟩ := (addObservations_spec os (boxBounds R a) _).mpr
      ⟨hb, fun o ho => (accepts_integer o v).mpr (hcuts o ho)⟩
    exact ⟨_, (cellTable_some_iff _ _ _ _).mpr ⟨d, hd, rfl, Paths.feasible_diagonal hv⟩⟩

section Representation

variable {p R : ℕ} {a : Fin (p + 1)} {os : List (Observation (p + 1))} {t : Paths.Table (p + 1)}

/-- A feasible compiled cell table has zero diagonal and satisfies the triangle inequality. -/
theorem cellTable_geometry (ht : cellTable R a os = some t) :
    (∀ i, Paths.read t i i = 0) ∧
    ∀ s i j, Paths.read t s j ≤ Paths.read t s i + Paths.read t i j := by
  obtain ⟨d, _, rfl, hdiag⟩ := (cellTable_some_iff _ _ _ _).mp ht
  rw [Paths.compute_correct]
  exact ⟨Paths.distance_diag d hdiag, fun s i j => Paths.distance_triangle d hdiag i s j⟩

/-- The representative actually returned for each feasible array. -/
@[expose] def cellRepresentative (R : ℕ) (a : Fin (p + 1)) (os : List (Observation (p + 1))) :
    Option (Fin (p + 1) → ℚ) :=
  (cellTable R a os).map fun t => representative (Paths.read t) a

/-- The averaged representative of a feasible cell table belongs to the tightened cell. -/
theorem representative_inCell (ht : cellTable R a os = some t) :
    inCell R a os (representative (Paths.read t) a) := by
  refine (inCell_iff_table ht _).mpr ⟨representative_anchor a, fun i j => ?_⟩
  rw [representative_difference]
  refine (div_le_iff₀ (by positivity : 0 < ((p + 1 : ℕ) : ℚ))).mpr ?_
  exact (sum_le_sum (g := fun _ => (Paths.read t i j : ℚ)) fun s _ => by
    exact_mod_cast (potential_bounds (cellTable_geometry ht).2 a j i s).2).trans_eq
      (by simp [mul_comm])

/-- Any representative returned by `cellRepresentative` obeys the anchor, box, and observations. -/
theorem cellRepresentative_sound {v : Fin (p + 1) → ℚ}
    (h : cellRepresentative R a os = some v) :
    v a = 0 ∧ (∀ i, (boxLower a i : ℚ) ≤ v i ∧ v i ≤ (boxUpper R a i : ℚ)) ∧
      ∀ o ∈ os, realizes o v := by
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  have hc := representative_inCell ht
  exact ⟨hc.1, hc.2.1, fun o ho => accepts_sound (hc.2.2 o ho)⟩

/-- All feature values in the cell lie between the two integer endpoints; the source
potentials attain them. This includes diagonal features and features using the dummy. -/
theorem feature_range (ht : cellTable R a os = some t) (i j : Fin (p + 1)) :
    (∀ v, inCell R a os v →
      (-(Paths.read t i j : ℚ) ≤ v i - v j ∧ v i - v j ≤ (Paths.read t j i : ℚ))) ∧
    (∃ v, inCell R a os v ∧ v i - v j = -(Paths.read t i j : ℚ)) ∧
      ∃ v, inCell R a os v ∧ v i - v j = (Paths.read t j i : ℚ) := by
  obtain ⟨hdiag, htri⟩ := cellTable_geometry ht
  have hpot (s) : inCell R a os (fun i => (potential (Paths.read t) a s i : ℚ)) :=
    (inCell_iff_table ht _).mpr ⟨by simp [potential], fun i j => by
      dsimp only
      exact_mod_cast (potential_bounds htri a j i s).2⟩
  obtain ⟨hi, hj⟩ := potential_extremes hdiag a i j
  exact ⟨fun v hv => let h := ((inCell_iff_table ht v).mp hv).2; ⟨by linarith [h i j], h j i⟩,
    ⟨_, hpot i, by exact_mod_cast hi⟩, ⟨_, hpot j, by exact_mod_cast hj⟩⟩

end Representation

/-! ## Threshold comparison cells and product enumeration -/

namespace Cells

/-- The initial interval, or an observed threshold and a bit indicating
whether the value equals that threshold or lies in the interval above it. -/
abbrev Cell {α : Type*} (thresholds : Finset α) := Option (↥thresholds × Bool)

variable {α : Type*}

/-- Encode a feature value by its predecessor among the observed thresholds. -/
@[expose] def encode [LinearOrder α] (thresholds : Finset α) (x : α) : Cell thresholds :=
  let below := thresholds.filter (· ≤ x)
  if h : below.Nonempty then
    some (⟨below.max' h, (mem_filter.mp (below.max'_mem h)).1⟩,
      decide (x = below.max' h))
  else none

/-- Recover a three-way comparison from a cell and an observed threshold. -/
@[expose] def decode [LinearOrder α] {thresholds : Finset α} (c : Cell thresholds)
    (θ : α) : Ordering :=
  match c with
  | none => .lt
  | some (pred, hit) =>
    if θ < pred.val then .gt
    else if θ = pred.val then (if hit then .eq else .gt)
    else .lt

/-- Decoding an encoded value at any observed threshold recovers its exact comparison. -/
@[simp, scoped grind =]
theorem decode_encode [LinearOrder α] (thresholds : Finset α) (x : α) {θ : α}
    (hθ : θ ∈ thresholds) :
    decode (encode thresholds x) θ = compare x θ := by
  by_cases h : (thresholds.filter (· ≤ x)).Nonempty
  · have hm : (thresholds.filter (· ≤ x)).max' h ≤ x :=
      (mem_filter.mp ((thresholds.filter (· ≤ x)).max'_mem h)).2
    rw [encode, dite_eq_left h]
    dsimp only [decode]
    rcases lt_trichotomy θ ((thresholds.filter (· ≤ x)).max' h) with ht | rfl | ht
    · simpa [ht] using (compare_gt_iff_gt.mpr (ht.trans_le hm)).symm
    · by_cases hx : x = (thresholds.filter (· ≤ x)).max' h
      · simp only [lt_irrefl, ↓reduceIte, decide_eq_true hx, (compare_eq_iff_eq.mpr hx).symm]
      · simpa [hx] using (compare_gt_iff_gt.mpr (lt_of_le_of_ne hm (Ne.symm hx))).symm
    · have hx : x < θ := lt_of_not_ge fun he =>
        not_le_of_gt ht ((thresholds.filter (· ≤ x)).le_max' θ (mem_filter.mpr ⟨hθ, he⟩))
      simpa [not_lt_of_ge ht.le, ne_of_gt ht] using (compare_lt_iff_lt.mpr hx).symm
  · have hx : x < θ := lt_of_not_ge fun hle => h ⟨θ, mem_filter.mpr ⟨hθ, hle⟩⟩
    rw [encode, dite_eq_right h]
    exact (compare_lt_iff_lt.mpr hx).symm

/-- A finite set of `k` thresholds induces `2 * k + 1` comparison cells. -/
theorem card_cell (thresholds : Finset α) :
    Fintype.card (Cell thresholds) = 2 * thresholds.card + 1 := by
  simp [Cell, Fintype.card_option, Nat.mul_comm]

/-- The candidates enumerated when choosing one part for each feature.
Several codes can be ruled out later by difference-constraint feasibility. -/
@[expose] def enumerate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (thresholds : ι → Finset α) : Finset ((i : ι) → Cell (thresholds i)) :=
  univ

/-- The enumerated product cell set contains a code matching any feature-value vector on all
observed thresholds. -/
theorem contains_comparison_pattern [LinearOrder α] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (thresholds : ι → Finset α) (values : ι → α) :
    ∃ c ∈ enumerate thresholds, ∀ i θ, θ ∈ thresholds i →
      decode (c i) θ = compare (values i) θ := by
  exact ⟨fun i => encode (thresholds i) (values i), mem_univ _, fun i _θ => decode_encode _ _⟩

/-- Cardinality of `enumerate thresholds` as the product of per-feature cell counts. -/
theorem card_enumerate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (thresholds : ι → Finset α) :
    (enumerate thresholds).card = ∏ i, (2 * (thresholds i).card + 1) := by
  simp [enumerate, Fintype.card_pi, Nat.mul_comm]

/-- Uniform bound on `(enumerate thresholds).card` when each feature has at most `k` thresholds. -/
theorem card_enumerate_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (thresholds : ι → Finset α) (k : ℕ) (hk : ∀ i, (thresholds i).card ≤ k) :
    (enumerate thresholds).card ≤ (2 * k + 1) ^ Fintype.card ι := by
  rw [card_enumerate]
  exact (prod_le_prod (g := fun _ => 2 * k + 1) fun i _ => by
    have := hk i
    omega).trans_eq (by simp)

/-- For a constant number `d` of features, a uniform polynomial bound on
observed thresholds gives an explicit polynomial bound on the number of cells. -/
theorem card_enumerate_polynomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (thresholds : ι → Finset α) (X c d : ℕ) (hX : 3 ≤ X)
    (hd : Fintype.card ι ≤ d) (hk : ∀ i, (thresholds i).card ≤ X ^ c) :
    (enumerate thresholds).card ≤ X ^ ((c + 1) * d) := by
  have hXc : 0 < X ^ c := pow_pos (by omega) _
  have hbase : 2 * X ^ c + 1 ≤ X ^ (c + 1) := by
    have := Nat.mul_le_mul_left (X ^ c) hX
    rw [pow_succ]
    omega
  exact ((card_enumerate_le thresholds (X ^ c) hk).trans
    ((Nat.pow_le_pow_left hbase _).trans_eq (pow_mul ..).symm)).trans
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hd))

end Cells

/-! ## Logarithmic charge counting for shrinking integer widths -/

namespace Count

/-- Number of indices strictly before `t` at which a feature received a charge. -/
@[expose] def chargeCount (charged : ℕ → Bool) (t : ℕ) : ℕ :=
  ((range t).filter fun k => charged k).card

private theorem chargeCount_succ (charged : ℕ → Bool) (t : ℕ) :
    chargeCount charged (t + 1) = chargeCount charged t + if charged t then 1 else 0 := by
  unfold chargeCount
  by_cases h : charged t <;> simp [range_add_one, filter_insert, h]

/-- Section 7 of [OpenAI2026StronglyPolynomialLP]. A charged integer width is at least one.
Between charges its range can only contract. This bounds the number of charges even if every
threshold is chosen using all preceding replies. -/
theorem charge_count_le_log (p R T : ℕ) (hR : 0 < R)
    (width : ℕ → ℕ) (charged : ℕ → Bool) (hstart : width 0 ≤ 2 * R)
    (hmono : ∀ t < T, width (t + 1) ≤ width t)
    (hpos : ∀ t < T, charged t = true → 0 < width t)
    (hshrink : ∀ t < T, charged t = true →
      (width (t + 1) : ℝ) ≤ (1 - 1 / ((p : ℝ) + 1)) * width t) :
    (chargeCount charged T : ℝ) ≤ 1 + ((p : ℝ) + 1) * Real.log (2 * R) := by
  let s : ℝ := p + 1
  let M : ℝ := 2 * R
  have hs : 0 < s := by positivity
  have hM : 1 ≤ M := by
    dsimp only [M]
    exact_mod_cast (show 1 ≤ 2 * R by omega)
  have hcoef : 1 - 1 / s ≤ Real.exp (-(1 / s)) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(1 / s))
  have inv (n : ℕ) (hn : n ≤ T) :
      (width n : ℝ) ≤ M * Real.exp (-((chargeCount charged n : ℝ) / s)) ∧
      (chargeCount charged n : ℝ) ≤ 1 + s * Real.log M := by
    induction n with
    | zero =>
      simp only [chargeCount, range_zero, filter_empty, card_empty, Nat.cast_zero,
        zero_div, neg_zero, Real.exp_zero, mul_one]
      exact ⟨by
          dsimp only [M]
          exact_mod_cast hstart,
        add_nonneg zero_le_one (mul_nonneg hs.le (Real.log_nonneg hM))⟩
    | succ n ih =>
      obtain ⟨hw, hc⟩ := ih (by omega)
      have hnt : n < T := by omega
      by_cases he : charged n = true
      · have hE : Real.exp ((chargeCount charged n : ℝ) / s) ≤ M := by
          have h := (show (1 : ℝ) ≤ width n by exact_mod_cast hpos n hnt he).trans hw
          rwa [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), one_mul] at h
        have hbudget := (div_le_iff₀ hs).mp
          ((Real.le_log_iff_exp_le (lt_of_lt_of_le one_pos hM)).mpr hE)
        simp only [chargeCount_succ, he, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        refine ⟨((hshrink n hnt he).trans
          ((mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)).trans
            (mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le))).trans_eq ?_, by linarith⟩
        rw [add_div, neg_add, Real.exp_add]
        ring
      · simp only [chargeCount_succ, Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte,
          Nat.add_zero]
        exact ⟨(Nat.cast_le.mpr (hmono n hnt)).trans hw, hc⟩
  exact (inv T le_rfl).2

private theorem sum_chargeCount {ι : Type*} [Fintype ι] [DecidableEq ι]
    (feature : ℕ → ι) (t : ℕ) :
    ∑ i, chargeCount (fun k => decide (feature k = i)) t = t := by
  induction t with
  | zero => simp [chargeCount]
  | succ t ih => simp [chargeCount_succ, sum_add_distrib, ih]

/-- Charge each exceptional trial to one feature of one skeleton, using the
product of the skeleton and feature types for `ι` if appropriate. -/
theorem exceptional_trials_le {ι : Type*} [Fintype ι]
    (p : ι → ℕ) (R T : ℕ) (hR : 0 < R)
    (feature : ℕ → ι) (width : ι → ℕ → ℕ)
    (hstart : ∀ i, width i 0 ≤ 2 * R)
    (hmono : ∀ i t, t < T → width i (t + 1) ≤ width i t)
    (hpos : ∀ t < T, 0 < width (feature t) t)
    (hshrink : ∀ t < T, (width (feature t) (t + 1) : ℝ) ≤
      (1 - 1 / ((p (feature t) : ℝ) + 1)) * width (feature t) t) :
    (T : ℝ) ≤ ∑ i, (1 + ((p i : ℝ) + 1) * Real.log (2 * R)) := by
  classical
  rw [show (T : ℝ) = ∑ i, (chargeCount (fun t => decide (feature t = i)) T : ℝ) by
    exact_mod_cast (sum_chargeCount feature T).symm]
  exact sum_le_sum fun i _ => charge_count_le_log (p i) R T hR (width i)
    (fun t => decide (feature t = i)) (hstart i) (hmono i)
    (fun t ht e => by simpa [← of_decide_eq_true e] using hpos t ht)
    (fun t ht e => by simpa [← of_decide_eq_true e] using hshrink t ht)

end Count

/-! ## Adaptive disagreements in a nested sequence of true cells -/

/-- The range of `v i - v j` is an integer width in a feasible closed cell. -/
@[expose] def featureWidth {n : ℕ} (t : Paths.Table n) (i j : Fin n) : ℕ :=
  (Paths.read t j i + Paths.read t i j).toNat

section Adaptive

variable {p R : ℕ} {a : Fin (p + 1)} {os os' : List (Observation (p + 1))}
  {t t' : Paths.Table (p + 1)}

/-- For a feasible cell table, the natural-number `featureWidth` casts back to the exact integer
sum `read t j i + read t i j`. -/
theorem cast_featureWidth (ht : cellTable R a os = some t) (i j : Fin (p + 1)) :
    ((featureWidth t i j : ℕ) : ℤ) = Paths.read t j i + Paths.read t i j := by
  apply Int.toNat_of_nonneg
  obtain ⟨hd, htri⟩ := cellTable_geometry ht
  simpa [hd] using htri j i j

/-- Adding observations shrinks the tightened cell. -/
theorem inCell_mono (hsub : os ⊆ os') {v : Fin (p + 1) → ℚ} (h' : inCell R a os' v) :
    inCell R a os v :=
  ⟨h'.1, h'.2.1, fun o ho => h'.2.2 o (hsub ho)⟩

/-- Widths start at most `2 * R`, including features involving the dummy vertex. -/
theorem featureWidth_le_two_mul (ht : cellTable R a os = some t) (i j : Fin (p + 1)) :
    featureWidth t i j ≤ 2 * R := by
  obtain ⟨_, ⟨v, hv, hlo⟩, w, hw, hhi⟩ := feature_range ht i j
  have hb (i : Fin (p + 1)) : (boxUpper R a i : ℚ) - (boxLower a i : ℚ) ≤ R := by
    by_cases he : i = a <;> simp [boxUpper, boxLower, he]
  have hInt : ((featureWidth t i j : ℕ) : ℤ) ≤ 2 * (R : ℤ) := by
    rw [cast_featureWidth ht]
    have hq : (Paths.read t j i : ℚ) + (Paths.read t i j : ℚ) ≤ 2 * (R : ℚ) := by
      linarith [(hv.2.1 i).1, (hv.2.1 j).2, (hw.2.1 i).2, (hw.2.1 j).1, hb i, hb j]
    exact_mod_cast hq
  exact_mod_cast hInt

/-- Adding adaptive thresholds can only decrease the feature range. -/
theorem featureWidth_mono (hsub : os ⊆ os') (ht : cellTable R a os = some t)
    (ht' : cellTable R a os' = some t') (i j : Fin (p + 1)) :
    featureWidth t' i j ≤ featureWidth t i j := by
  obtain ⟨bound, _, _⟩ := feature_range ht i j
  obtain ⟨_, ⟨v, hv, hlo⟩, w, hw, hhi⟩ := feature_range ht' i j
  have hInt : ((featureWidth t' i j : ℕ) : ℤ) ≤ ((featureWidth t i j : ℕ) : ℤ) := by
    rw [cast_featureWidth ht', cast_featureWidth ht]
    exact_mod_cast (by linarith [(bound v (inCell_mono hsub hv)).1,
      (bound w (inCell_mono hsub hw)).2] :
      (Paths.read t' j i : ℚ) + (Paths.read t' i j : ℚ) ≤
        (Paths.read t j i : ℚ) + (Paths.read t i j : ℚ))
  exact_mod_cast hInt

/-- Every newly learned comparison that disagrees with the current representative
charges a positive integral width and contracts it by the claimed factor. -/
theorem observed_disagreement (hsub : os ⊆ os') (ht : cellTable R a os = some t)
    (ht' : cellTable R a os' = some t') (o : Observation (p + 1)) (hmem : o ∈ os')
    (hdis : ¬ realizes o (representative (Paths.read t) a)) :
    0 < featureWidth t o.i o.j ∧
    (featureWidth t' o.i o.j : ℚ) ≤ (1 - 1 / (p + 1 : ℕ)) * (featureWidth t o.i o.j : ℚ) := by
  obtain ⟨bound, _, _⟩ := feature_range ht o.i o.j
  obtain ⟨b', ⟨v, hv, hlo⟩, w, hw, hhi⟩ := feature_range ht' o.i o.j
  have hlow := hlo ▸ (bound v (inCell_mono hsub hv)).1
  have hhigh := hhi ▸ (bound w (inCell_mono hsub hw)).2
  have hwidth := hhi ▸ (b' w hw).1
  have hleft : compare (-(Paths.read t' o.i o.j : ℚ)) o.threshold = o.side :=
    hlo ▸ accepts_sound (hv.2.2 o hmem)
  have hright : compare (Paths.read t' o.j o.i : ℚ) o.threshold = o.side :=
    hhi ▸ accepts_sound (hw.2.2 o hmem)
  obtain ⟨diag, tri⟩ := cellTable_geometry ht
  have contraction := exceptional_width (k := ((p + 1 : ℕ) : ℚ)) ⟨hlow, hwidth, hhigh⟩
    (by exact_mod_cast (show 1 ≤ p + 1 by omega))
    (representative_feature_margin diag tri a o.i o.j) rfl (hright.trans hleft.symm)
    fun hh => hdis (hh.trans hleft)
  have castQ {os : List (Observation (p + 1))} {u : Paths.Table (p + 1)}
      (ho : cellTable R a os = some u) :
      (featureWidth u o.i o.j : ℚ) =
        (Paths.read u o.j o.i : ℚ) + (Paths.read u o.i o.j : ℚ) := by
    exact_mod_cast cast_featureWidth ho o.i o.j
  refine ⟨by
    by_contra! h
    have hz : (featureWidth t o.i o.j : ℚ) = 0 := by exact_mod_cast Nat.eq_zero_of_le_zero h
    rw [castQ ht] at hz
    obtain ⟨hcl, hcu⟩ := bound _ (representative_inCell ht)
    exact hdis (by
      change compare (representative (Paths.read t) a o.i -
        representative (Paths.read t) a o.j) o.threshold = o.side
      rw [show representative (Paths.read t) a o.i - representative (Paths.read t) a o.j =
        -(Paths.read t' o.i o.j : ℚ) by linarith]
      exact hleft),
    by simpa only [castQ ht', castQ ht, sub_neg_eq_add] using contraction⟩

end Adaptive

/-- The exception bound for an actual history of compiled cells, one per skeleton. All
selections and new thresholds may depend on past trials. Every exceptional interval ends
with a witnessed comparison mismatch; uncharged skeletons need only retain their cuts. -/
theorem adaptive_exception_bound {S : Type*} [Fintype S]
    (p : S → ℕ) (R T : ℕ) (hR : 0 < R) (a : ∀ s, Fin (p s + 1))
    (history : ∀ s, ℕ → List (Observation (p s + 1)))
    (tables : ∀ s, ℕ → Paths.Table (p s + 1))
    (compiled : ∀ s n, cellTable R (a s) (history s n) = some (tables s n))
    (retains : ∀ s n, n < T → history s n ⊆ history s (n + 1))
    (charged : ℕ → S) (obs : ∀ n, Observation (p (charged n) + 1))
    (new : ∀ n, n < T → obs n ∈ history (charged n) (n + 1))
    (wrong : ∀ n, n < T → ¬ realizes (obs n)
      (representative (Paths.read (tables (charged n) n)) (a (charged n)))) :
    (T : ℝ) ≤ ∑ s : S, ((p s + 1 : ℕ) : ℝ) ^ 2 *
      (1 + ((p s : ℝ) + 1) * Real.log (2 * R)) := by
  let I := (s : S) × (Fin (p s + 1) × Fin (p s + 1))
  have shrink (n) (hn : n < T) := observed_disagreement (retains (charged n) n hn)
    (compiled (charged n) n) (compiled (charged n) (n + 1)) (obs n) (new n hn) (wrong n hn)
  have total := Count.exceptional_trials_le (ι := I) (fun i => p i.1) R T hR
    (fun n => ⟨charged n, (obs n).i, (obs n).j⟩)
    (fun i n => featureWidth (tables i.1 n) i.2.1 i.2.2)
    (fun i => featureWidth_le_two_mul (compiled _ _) _ _)
    (fun i n hn => featureWidth_mono (retains _ _ hn) (compiled _ _) (compiled _ _) _ _)
    (fun n hn => (shrink n hn).1) fun n hn => by
      simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_sub, Rat.cast_add, Rat.cast_one,
        Rat.cast_div, Nat.cast_add, Nat.cast_one] using
        (Rat.cast_le (K := ℝ)).mpr (shrink n hn).2
  simpa [I, Fintype.sum_sigma, Fintype.sum_prod_type, sq, mul_add, mul_assoc] using total

/-! ## Rational expert generation from observed thresholds -/

namespace Experts

/-- An ordered pair specifies a difference of two coordinates. The dummy
coordinate permits single-variable comparisons in exactly the same format. -/
abbrev Feature (n : ℕ) := Fin n × Fin n

/-- A product assignment picking one comparison cell for each ordered coordinate feature. -/
abbrev Code {n : ℕ} (thresholds : Feature n → Finset ℚ) :=
  (f : Feature n) → Cells.Cell (thresholds f)

/-- Explicit finite enumeration of all cells induced by a finite set of rational thresholds. -/
@[expose, instance_reducible]
def cellEnum (s : Finset ℚ) : FinEnum (Cells.Cell s) :=
  FinEnum.ofList (none :: (s.attach.sort (· ≤ ·)).flatMap fun x =>
    [some (x, false), some (x, true)]) (by
    intro c
    cases c with
    | none => simp
    | some entry =>
      obtain ⟨x, b⟩ := entry
      cases b <;> simp)

/-- Explicit finite enumeration of all per-feature cell codes for `thresholds`. -/
@[expose, instance_reducible]
def codeEnum {n : ℕ} (thresholds : Feature n → Finset ℚ) : FinEnum (Code thresholds) :=
  @List.Pi.finEnum (Feature n) _ (fun f => Cells.Cell (thresholds f))
    (fun f => cellEnum (thresholds f))

/-- Enumerate in a fixed order, using the sorted list of thresholds at each feature. -/
@[expose] def codes {n : ℕ} (thresholds : Feature n → Finset ℚ) : List (Code thresholds) :=
  @FinEnum.toList (Code thresholds) (codeEnum thresholds)

/-- Every cell code appears in `codes thresholds`. -/
@[simp]
theorem mem_codes {n : ℕ} (thresholds : Feature n → Finset ℚ) (c : Code thresholds) :
    c ∈ codes thresholds := @FinEnum.mem_toList _ (codeEnum thresholds) c

/-- The length of `codes thresholds` matches `(Cells.enumerate thresholds).card`. -/
@[simp, scoped grind =]
theorem length_codes {n : ℕ} (thresholds : Feature n → Finset ℚ) :
    (codes thresholds).length = (Cells.enumerate thresholds).card := by
  simp only [codes, FinEnum.toList, List.length_map, List.length_finRange]
  exact @FinEnum.card_eq_fintypeCard (Code thresholds) (codeEnum thresholds) _

/-- Decode all historical comparisons of a particular finite cell. -/
@[expose] def observations {n : ℕ} (thresholds : Feature n → Finset ℚ) (c : Code thresholds) :
    List (Observation n) :=
  (FinEnum.toList (Feature n)).flatMap fun f =>
    ((thresholds f).sort (· ≤ ·)).map fun θ => ⟨f.1, f.2, θ, Cells.decode (c f) θ⟩

/-- Realizing every decoded observation of `c` is equivalent to matching `Cells.decode (c f)` on
every observed threshold. -/
theorem realizes_observations_iff {n : ℕ} (thresholds : Feature n → Finset ℚ)
    (c : Code thresholds) (v : Fin n → ℚ) :
    (∀ o ∈ observations thresholds c, realizes o v) ↔
    ∀ f : Feature n, ∀ θ ∈ thresholds f,
      compare (v f.1 - v f.2) θ = Cells.decode (c f) θ :=
  ⟨fun h f θ hθ => h ⟨f.1, f.2, θ, Cells.decode (c f) θ⟩
      (List.mem_flatMap.mpr ⟨f, FinEnum.mem_toList _,
        List.mem_map.mpr ⟨θ, by simpa using hθ, rfl⟩⟩),
   fun h o ho => by
     obtain ⟨f, _, hf⟩ := List.mem_flatMap.mp ho
     obtain ⟨θ, hθ, rfl⟩ := List.mem_map.mp hf
     exact h f θ (by simpa using hθ)⟩

/-- Code selected for an actual assignment, whether or not it is known to the algorithm. -/
@[expose] def trueCode {n : ℕ} (s : Feature n → Finset ℚ) (v : Fin n → ℚ) : Code s :=
  fun f => Cells.encode (s f) (v f.1 - v f.2)

/-- Decoded observation list for the true cell of `v`. -/
@[expose] def trueObservations {n : ℕ} (s : Feature n → Finset ℚ) (v : Fin n → ℚ) :
    List (Observation n) :=
  observations s (trueCode s v)

/-- Characterization of membership in `observations s c`. -/
theorem mem_observations_iff {n : ℕ} (s : Feature n → Finset ℚ) (c : Code s)
    (o : Observation n) :
    o ∈ observations s c ↔ o.threshold ∈ s (o.i, o.j) ∧
      o.side = Cells.decode (c (o.i, o.j)) o.threshold := by
  obtain ⟨i, j, θ, side⟩ := o
  refine ⟨fun h => ?_, fun ⟨hθ, hs⟩ => ?_⟩
  · obtain ⟨⟨i', j'⟩, _, hf⟩ := List.mem_flatMap.mp h
    obtain ⟨θ', hθ', e⟩ := List.mem_map.mp hf
    cases e
    exact ⟨by simpa using hθ', rfl⟩
  · exact List.mem_flatMap.mpr ⟨(i, j), FinEnum.mem_toList _,
      List.mem_map.mpr ⟨θ, by simpa using hθ, by simpa using hs.symm⟩⟩

/-- Characterization of membership in `trueObservations s v`. -/
theorem mem_trueObservations_iff {n : ℕ} (s : Feature n → Finset ℚ) (v : Fin n → ℚ)
    (o : Observation n) :
    o ∈ trueObservations s v ↔ o.threshold ∈ s (o.i, o.j) ∧ realizes o v := by
  rw [trueObservations, mem_observations_iff]
  exact and_congr_right fun hθ => by
    simpa [trueCode, Cells.decode_encode _ _ hθ, realizes] using eq_comm

/-- Adding thresholds monotonically enlarges `trueObservations`. -/
theorem trueObservations_mono {n : ℕ} {s s' : Feature n → Finset ℚ} (v : Fin n → ℚ)
    (h : ∀ f, s f ⊆ s' f) : trueObservations s v ⊆ trueObservations s' v := fun _ ho =>
  let ⟨hθ, hs⟩ := (mem_trueObservations_iff _ _ _).mp ho
  (mem_trueObservations_iff _ _ _).mpr ⟨h _ hθ, hs⟩

/-- Every integral point in the box induces a feasible compiled cell table on its true
observations. -/
theorem trueTable_exists {n : ℕ} (R : ℕ) (a : Fin n) (s : Feature n → Finset ℚ)
    (z : Fin n → ℤ) (ha : z a = 0) (hb : ∀ i, boxLower a i ≤ z i ∧ z i ≤ boxUpper R a i) :
    ∃ t, cellTable R a (trueObservations s (fun i => (z i : ℚ))) = some t :=
  (cellTable_iff_integer _ _ _).mpr
    ⟨z, ha, hb, fun o ho => ((mem_trueObservations_iff _ _ o).mp ho).2⟩

/-- Append one rational expert for each feasible cell. The size of the raw
integer box has no role in this enumeration. -/
@[expose] def generate {p : ℕ} (R : ℕ) (a : Fin (p + 1))
    (thresholds : Feature (p + 1) → Finset ℚ) : List (Fin (p + 1) → ℚ) :=
  (codes thresholds).filterMap fun c => cellRepresentative R a (observations thresholds c)

/-- The representative of any feasible true cell appears in `generate R a s`. -/
theorem trueTable_selected_mem_generate {p R : ℕ} {a : Fin (p + 1)}
    {s : Feature (p + 1) → Finset ℚ} {v : Fin (p + 1) → ℚ} {t : Paths.Table (p + 1)}
    (ht : cellTable R a (trueObservations s v) = some t) :
    representative (Paths.read t) a ∈ generate R a s :=
  List.mem_filterMap.mpr ⟨trueCode s v, mem_codes _ _, by
    change cellRepresentative R a (trueObservations s v) = some _
    simp [cellRepresentative, ht]⟩

/-- Every returned expert obeys the box and its decoded past comparisons. -/
theorem generated_sound {p R : ℕ} {a : Fin (p + 1)} {s : Feature (p + 1) → Finset ℚ}
    {v : Fin (p + 1) → ℚ} (hv : v ∈ generate R a s) :
    v a = 0 ∧ (∀ i, (boxLower a i : ℚ) ≤ v i ∧ v i ≤ (boxUpper R a i : ℚ)) ∧
    ∃ c : Code s, ∀ f : Feature (p + 1), ∀ θ ∈ s f,
      compare (v f.1 - v f.2) θ = Cells.decode (c f) θ := by
  obtain ⟨c, _, hc⟩ := List.mem_filterMap.mp hv
  obtain ⟨ha, hb, h⟩ := cellRepresentative_sound hc
  exact ⟨ha, hb, c, (realizes_observations_iff s c v).mp h⟩

private theorem inCell_trueObservations_agrees {n R : ℕ} {a : Fin n}
    {s : Feature n → Finset ℚ} {q v : Fin n → ℚ}
    (hv : inCell R a (trueObservations s q) v) (f : Feature n) (θ : ℚ) (hθ : θ ∈ s f) :
    compare (v f.1 - v f.2) θ = compare (q f.1 - q f.2) θ := by
  have h := accepts_sound (hv.2.2 ⟨f.1, f.2, θ, compare (q f.1 - q f.2) θ⟩
    ((mem_trueObservations_iff s q _).mpr ⟨hθ, rfl⟩))
  change compare _ _ = _ at h
  exact h

/-- Every hidden integral assignment has an actually enumerated representative
with the same full comparison pattern, including ties. -/
theorem generated_complete {p : ℕ} (R : ℕ) (a : Fin (p + 1)) (s : Feature (p + 1) → Finset ℚ)
    (z : Fin (p + 1) → ℤ) (ha : z a = 0)
    (hb : ∀ i, boxLower a i ≤ z i ∧ z i ≤ boxUpper R a i) :
    ∃ v ∈ generate R a s, ∀ f : Feature (p + 1), ∀ θ ∈ s f,
      compare (v f.1 - v f.2) θ = compare ((z f.1 : ℚ) - (z f.2 : ℚ)) θ := by
  obtain ⟨t, ht⟩ := trueTable_exists R a s z ha hb
  exact ⟨representative (Paths.read t) a, trueTable_selected_mem_generate ht,
    fun f θ hθ => inCell_trueObservations_agrees (representative_inCell ht) f θ hθ⟩

/-- Coarse upper bound on `(generate R a s).length` in terms of the maximum threshold count `k`. -/
theorem length_generate_le {p : ℕ} (R : ℕ) (a : Fin (p + 1)) (s : Feature (p + 1) → Finset ℚ)
    (k : ℕ) (hk : ∀ f, (s f).card ≤ k) :
    (generate R a s).length ≤ (2 * k + 1) ^ ((p + 1) * (p + 1)) :=
  ((List.length_filterMap_le ..).trans_eq (length_codes s)).trans
    (by simpa [Feature] using Cells.card_enumerate_le s k hk)

/-- Features that were never compared have just one cell and do not contribute
to the exponent. This lets the dummy and repeated features be treated uniformly. -/
theorem length_generate_le_active {p : ℕ} (R : ℕ) (a : Fin (p + 1))
    (s : Feature (p + 1) → Finset ℚ) (active : Finset (Feature (p + 1))) (k : ℕ)
    (hk : ∀ f ∈ active, (s f).card ≤ k) (hinactive : ∀ f ∉ active, s f = ∅) :
    (generate R a s).length ≤ (2 * k + 1) ^ active.card := by
  refine ((List.length_filterMap_le ..).trans_eq
    ((length_codes s).trans (Cells.card_enumerate s))).trans ?_
  rw [← Finset.prod_subset (subset_univ active) fun f _ hno => by simp [hinactive f hno]]
  exact (Finset.prod_le_prod (g := fun _ => 2 * k + 1) fun f hf => by
    have := hk f hf
    omega).trans_eq (by simp)

end Experts

/-! ## Selecting the actually generated expert for the hidden integer assignment -/

namespace Selections

/-- Total table lookup for the cell of `z`. For hidden assignments in the box the
fallback is unreachable, as proved by `table_spec`. -/
@[expose] def table {n : ℕ} (R : ℕ) (a : Fin n) (s : Experts.Feature n → Finset ℚ)
    (z : Fin n → ℤ) : Paths.Table n :=
  (cellTable R a (Experts.trueObservations s fun i => (z i : ℚ))).getD
    (Paths.tabulate fun _ _ => 0)

/-- For an anchored integer vector in the box, `cellTable` produces `some (table R a s z)`. -/
theorem table_spec {n : ℕ} {R : ℕ} {a : Fin n} {z : Fin n → ℤ}
    (s : Experts.Feature n → Finset ℚ) (ha : z a = 0)
    (hb : ∀ i, boxLower a i ≤ z i ∧ z i ≤ boxUpper R a i) :
    cellTable R a (Experts.trueObservations s fun i => (z i : ℚ)) =
      some (table R a s z) := by
  obtain ⟨t, ht⟩ := Experts.trueTable_exists R a s z ha hb
  simp [table, ht]

/-- This rational assignment is used only in the proof to identify a generated entry. -/
@[expose] def selected {p : ℕ} (R : ℕ) (a : Fin (p + 1))
    (s : Experts.Feature (p + 1) → Finset ℚ) (z : Fin (p + 1) → ℤ) : Fin (p + 1) → ℚ :=
  representative (Paths.read (table R a s z)) a

/-- The hidden-cell representative `selected R a s z` belongs to the generated expert list. -/
theorem selected_mem {p R : ℕ} {a : Fin (p + 1)} {z : Fin (p + 1) → ℤ}
    (s : Experts.Feature (p + 1) → Finset ℚ) (ha : z a = 0)
    (hb : ∀ i, boxLower a i ≤ z i ∧ z i ≤ boxUpper R a i) :
    selected R a s z ∈ Experts.generate R a s :=
  Experts.trueTable_selected_mem_generate (table_spec s ha hb)

/-- The selected representative agrees with `z` on every observed threshold. -/
theorem selected_agrees {p R : ℕ} {a : Fin (p + 1)} {z : Fin (p + 1) → ℤ}
    (s : Experts.Feature (p + 1) → Finset ℚ) (ha : z a = 0)
    (hb : ∀ i, boxLower a i ≤ z i ∧ z i ≤ boxUpper R a i)
    (f : Experts.Feature (p + 1)) (θ : ℚ) (hθ : θ ∈ s f) :
    compare (selected R a s z f.1 - selected R a s z f.2) θ =
    compare ((z f.1 : ℚ) - (z f.2 : ℚ)) θ := by
  dsimp only [selected]
  exact Experts.inCell_trueObservations_agrees (representative_inCell (table_spec s ha hb)) f θ hθ

/-- Exception count for thresholds and raw observations, with the actual representative
selected in the hidden cell. Feasibility of all successive compilations is derived from
the same integral hidden assignment. -/
theorem number_of_changes {S : Type*} [Fintype S]
    (p : S → ℕ) (R T : ℕ) (hR : 0 < R) (a : ∀ s, Fin (p s + 1))
    (z : ∀ s, Fin (p s + 1) → ℤ) (ha : ∀ s, z s (a s) = 0)
    (hb : ∀ s i, boxLower (a s) i ≤ z s i ∧ z s i ≤ boxUpper R (a s) i)
    (seen : ∀ s, ℕ → Experts.Feature (p s + 1) → Finset ℚ)
    (retain : ∀ s t, t < T → ∀ f, seen s t f ⊆ seen s (t + 1) f)
    (charged : ℕ → S) (feature : ∀ t, Experts.Feature (p (charged t) + 1)) (θ : ℕ → ℚ)
    (new : ∀ t, t < T → θ t ∈ seen (charged t) (t + 1) (feature t))
    (wrong : ∀ t, t < T →
      let f := feature t
      let v := selected R (a (charged t)) (seen (charged t) t) (z (charged t))
      compare (v f.1 - v f.2) (θ t) ≠
        compare ((z (charged t) f.1 : ℚ) - (z (charged t) f.2 : ℚ)) (θ t)) :
    (T : ℝ) ≤ ∑ s : S, ((p s + 1 : ℕ) : ℝ) ^ 2 *
      (1 + ((p s : ℝ) + 1) * Real.log (2 * R)) := by
  let q (s : S) (i : Fin (p s + 1)) : ℚ := z s i
  let os (s : S) (t : ℕ) := Experts.trueObservations (seen s t) (q s)
  let o (t : ℕ) : Observation (p (charged t) + 1) :=
    ⟨(feature t).1, (feature t).2, θ t,
      compare (q (charged t) (feature t).1 - q (charged t) (feature t).2) (θ t)⟩
  apply adaptive_exception_bound p R T hR a os (fun s t => table R (a s) (seen s t) (z s))
    (fun s t => table_spec _ (ha s) (hb s))
    (fun s t ht => Experts.trueObservations_mono _ (retain s t ht)) charged o
  · intro t ht
    exact (Experts.mem_trueObservations_iff _ _ _).mpr ⟨new t ht, rfl⟩
  · exact wrong

end Selections

end Learning

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame
