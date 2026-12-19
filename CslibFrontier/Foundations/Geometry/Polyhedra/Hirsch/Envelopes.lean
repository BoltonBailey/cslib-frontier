/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Plate

/-!
# Convex envelopes, quadratic perturbations, and block carriers

Develops closure properties and asymptotic perturbation lemmas for affine-supported functions
(`Cslib.Polyhedra.Hirsch.Layer.Supported`) over finite time sets, including tangent lines to
`x ↦ x ^ 2` (`Cslib.Polyhedra.Hirsch.Layer.tangent`), small perturbations and large-curvature
domination (`perturb_square`, `big_square`), and block-separating affine envelopes
(`Cslib.Polyhedra.Hirsch.Layer.Carrier`) in [OpenAI2026Hirsch].

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.tangent`: tangent line `y ↦ 2 * x * y - x ^ 2` to the parabola
  `y ↦ y ^ 2` at `x`.
* `Cslib.Polyhedra.Hirsch.Layer.Carrier`: family of affine lines indexed by block number, vanishing
  on block `0`, such that each point's own block line strictly dominates all other blocks at its
  time.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.tangent_le`: the tangent line to `y ↦ y ^ 2` stays everywhere at or
  below `y ^ 2`.
* `Cslib.Polyhedra.Hirsch.Layer.Supported.const`, `Cslib.Polyhedra.Hirsch.Layer.Supported.add`,
  `Cslib.Polyhedra.Hirsch.Layer.Supported.scale`, `Cslib.Polyhedra.Hirsch.Layer.Supported.square`:
  closure of `Supported` under constants, sums, nonnegative scaling, and squaring.
* `Cslib.Polyhedra.Hirsch.Layer.small_positive`, `Cslib.Polyhedra.Hirsch.Layer.eventually_small`,
  `Cslib.Polyhedra.Hirsch.Layer.eventually_big`: elementary filter helpers for asymptotic parameter
  selection.
* `Cslib.Polyhedra.Hirsch.Layer.perturb_square`, `Cslib.Polyhedra.Hirsch.Layer.big_square`:
  sufficiently small perturbations of a positive parabola and sufficiently large parabolic
  additions to an arbitrary finite function are `Supported`.
* `Cslib.Polyhedra.Hirsch.Layer.Carrier.exists_of_order`: every finite time-ordered block
  assignment admits a `Carrier`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Envelopes` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace Cslib.Polyhedra.Hirsch.Layer

variable {T : Type*} {time : T → ℝ}

/-- Tangent line `y ↦ 2 * x * y - x ^ 2` to the parabola `y ↦ y ^ 2` at `x`. -/
def tangent (x : ℝ) : Line := ⟨2 * x, -x ^ 2⟩

@[simp] theorem tangent_self (x : ℝ) : tangent x x = x ^ 2 := by change 2 * x * x+-x ^ 2 = _; ring

/-- The tangent line `tangent x` lies everywhere at or below `y ^ 2`. -/
theorem tangent_le (x y : ℝ) : tangent x y ≤ y ^ 2 := by
  change 2 * x * y+-x ^ 2 ≤ _
  nlinarith [sq_nonneg (y - x)]

/-- Away from the tangency point (`x ≠ y`), `tangent x y` is strictly less than `y ^ 2`. -/
private theorem tangent_lt {x y : ℝ} (hn : x ≠ y) : tangent x y < y ^ 2 := by
  change 2 * x * y+-x ^ 2 < _
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]

namespace Supported

/-- Every constant function is `Supported` over any `time` assignment. -/
theorem const (time : T → ℝ) (a : ℝ) : Supported time (fun _ => a) :=
  fun _ => ⟨Line.const a, Line.const_apply .., fun _ => (Line.const_apply ..).le⟩

/-- The pointwise sum of two `Supported` functions is `Supported`. -/
theorem add {f g : T → ℝ} (hf : Supported time f) (hg : Supported time g) :
    Supported time (fun t => f t + g t) := by
  intro t
  refine ⟨hf.line t + hg.line t, by simp [touch], fun s => ?_⟩
  simpa using add_le_add (hf.below t s) (hg.below t s)

/-- Multiplying a `Supported` function by a nonnegative scalar preserves `Supported`. -/
theorem scale {f : T → ℝ} (hf : Supported time f) {a : ℝ} (ha : 0 ≤ a) :
    Supported time (fun t => a * f t) := by
  intro t
  refine ⟨a • hf.line t, by simp [touch], fun s => ?_⟩
  simpa using mul_le_mul_of_nonneg_left (hf.below t s) ha

/-- The quadratic function `t ↦ (time t) ^ 2` is `Supported` via its tangent lines. -/
theorem square (time : T → ℝ) : Supported time (fun t => (time t) ^ 2) :=
  fun t => ⟨tangent (time t), tangent_self _, fun s => tangent_le _ (time s)⟩

end Supported

/-- Extracts a strictly positive real satisfying a property that holds eventually near `0`. -/
theorem small_positive {p : ℝ → Prop} (hp : ∀ᶠ x in 𝓝 (0 : ℝ), p x) : ∃ x > 0, p x := by
  obtain ⟨r, hr, hh⟩ := Metric.eventually_nhds_iff.mp hp
  exact ⟨r / 2, half_pos hr,
    hh (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; linarith)⟩

/-- For `0 < b`, the inequality `x * a < b` holds for all `x` sufficiently close to `0`. -/
theorem eventually_small {a b : ℝ} (hb : 0 < b) : ∀ᶠ x in 𝓝 (0 : ℝ), x * a < b := by
  exact (continuous_id.mul continuous_const).continuousAt.eventually_lt
    continuous_const.continuousAt
    (by simpa using hb)

/-- For `0 < a`, the inequality `b < x * a` holds for all sufficiently large `x`. -/
theorem eventually_big {a b : ℝ} (ha : 0 < a) : ∀ᶠ x : ℝ in atTop, b < x * a :=
  (eventually_gt_atTop (b / a)).mono fun _ hh => (div_lt_iff₀ ha).mp hh

/-- On a finite domain with injective `time`, a sufficiently small perturbation `a * f` of a
strictly positive parabola `R * (time t) ^ 2` remains `Supported`. -/
theorem perturb_square [Finite T] (hi : Function.Injective time) {R : ℝ} (hr : 0 < R) (f : T → ℝ) :
    ∀ᶠ a in 𝓝 (0 : ℝ), Supported time (fun t => R * (time t) ^ 2 + a * f t) := by
  have ev : ∀ᶠ a in 𝓝 (0 : ℝ), ∀ t s,
    a * (f t - f s) ≤ R * ((time s) ^ 2 - tangent (time t) (time s)) := by
    apply eventually_all.mpr
    intro t
    apply eventually_all.mpr
    intro s
    by_cases hn : t = s
    · subst s
      simp
    · exact (eventually_small (mul_pos hr (sub_pos.mpr (tangent_lt (hi.ne hn))))).mono fun _ h =>
      h.le
  filter_upwards [ev] with a ha t
  refine ⟨R • tangent (time t) + Line.const (a * f t), by simp, fun s => ?_⟩
  simp only [Line.add_apply, Line.smul_apply, Line.const_apply]
  linarith [ha t s]

/-- On a finite domain with injective `time`, adding `a * ((time t) ^ 2 - 1)` for sufficiently
large `a` turns any function `f` into a `Supported` function. -/
theorem big_square [Finite T] (hi : Function.Injective time) (f : T → ℝ) :
    ∀ᶠ a : ℝ in atTop, Supported time (fun t => a * ((time t) ^ 2 - 1) + f t) := by
  have ev : ∀ᶠ a : ℝ in atTop, ∀ t s, f t - f s ≤ a * ((time s) ^ 2 - tangent (time t) (time s)) :=
    by
    apply eventually_all.mpr
    intro t
    apply eventually_all.mpr
    intro s
    by_cases hn : t = s
    · subst s
      simp
    · exact (eventually_big (sub_pos.mpr (tangent_lt (hi.ne hn)))).mono fun _ h => h.le
  filter_upwards [ev] with a ha t
  refine ⟨a • tangent (time t) + Line.const (f t - a), by simp; ring, fun s => ?_⟩
  simp only [Line.add_apply, Line.smul_apply, Line.const_apply]
  linarith [ha t s]

/-- Family of affine lines indexed by natural-number blocks, zero on block `0`, such that at each
point `t` the line for `block t` strictly dominates every other block's line at `time t`. -/
structure Carrier (time : T → ℝ) (block : T → ℕ) where
  /-- Affine line associated to each block index. -/
  line : ℕ → Line
  /-- Block `0` is represented by the identically zero line. -/
  zero : line 0 = Line.const 0
  /-- At every point `t`, the line for `block t` strictly dominates `line j` for all `j ≠ block t`.
  -/
  highest : ∀ t j, j ≠ block t → line j (time t) < line (block t) (time t)

namespace Carrier

variable {block : T → ℕ}

/-- Piecewise-slope family of affine lines built from separating thresholds `sep`, increasing the
slope by `1` across each threshold. -/
private def staircase (sep : ℕ → ℝ) : ℕ → Line
  | 0 => Line.const 0
  | n + 1 => staircase sep n + ⟨1, -sep n⟩

/-- Any finite block assignment strictly ordered with respect to `time` admits a `Carrier`. -/
theorem exists_of_order [Finite T] (ho : ∀ s t, block s < block t → time s < time t) :
    Nonempty (Carrier time block) := by
  classical
  have hs : ∀ j : ℕ, ∃ x : ℝ, (∀ t, block t ≤ j → time t < x) ∧ (∀ t, j < block t → x < time t) :=
    by
    intro j
    let left := {t | block t ≤ j}
    let right := {t | j < block t}
    by_cases hl : left.Nonempty
    swap
    · obtain ⟨m, hm⟩ := (Set.finite_range time).bddBelow
      exact ⟨m - 1, fun t ht => (hl ⟨t, ht⟩).elim, fun t _ => by linarith [hm (mem_range_self t)]⟩
    by_cases hr : right.Nonempty
    swap
    · obtain ⟨m, hm⟩ := (Set.finite_range time).bddAbove
      exact ⟨m + 1, fun t _ => by linarith [hm (mem_range_self t)], fun t ht => (hr ⟨t, ht⟩).elim⟩
    obtain ⟨s, hs, hmax⟩ := left.toFinite.exists_maximalFor time left hl
    obtain ⟨t, ht, hmin⟩ := right.toFinite.exists_minimalFor time right hr
    obtain ⟨x, hx, hy⟩ := exists_between (ho s t (lt_of_le_of_lt hs ht))
    refine ⟨x, fun u hu => lt_of_le_of_lt ?_ hx, fun u hu => lt_of_lt_of_le hy ?_⟩
    · exact le_of_not_gt (fun hh => hh.not_ge (hmax hu hh.le))
    · exact le_of_not_gt (fun hh => hh.not_ge (hmin hu hh.le))
  choose sep hl hr using hs
  refine ⟨⟨staircase sep, rfl, fun t j hn => ?_⟩⟩
  let f := fun n => staircase sep n (time t)
  have step : ∀ n, f (n + 1) = f n + time t - sep n := by
    intro n
    unfold f
    rw [staircase, Line.add_apply]
    change _ + (1 * time t + -sep n) = _
    ring
  rcases lt_or_gt_of_ne hn with hh | hh
  · have inc : ∀ n, j < n → n ≤ block t → f j < f n := by
      intro n
      induction n with
      | zero => omega
      | succ n ih =>
        intro h₁ h₂
        have hu : f n < f (n + 1) := by rw [step]; linarith [hr n t (by omega)]
        rcases Nat.eq_or_lt_of_le (by omega : j ≤ n) with rfl | hj
        · exact hu
        · exact (ih hj (by omega)).trans hu
    exact inc _ hh le_rfl
  · have dec : ∀ n, block t < n → f n < f (block t) := by
      intro n
      induction n with
      | zero => omega
      | succ n ih =>
        intro h₁
        have hu : f (n + 1) < f n := by rw [step]; linarith [hl n t (by omega)]
        rcases Nat.eq_or_lt_of_le (by omega : block t ≤ n) with he | hj
        · exact he.symm ▸ hu
        · exact hu.trans (ih hj)
    exact dec _ hh

end Carrier
end Cslib.Polyhedra.Hirsch.Layer
