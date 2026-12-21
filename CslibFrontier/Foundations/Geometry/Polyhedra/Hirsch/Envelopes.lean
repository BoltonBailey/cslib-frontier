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

private theorem line_mk_apply (s o x : ℝ) : (Line.mk s o) x = s * x + o := rfl

/-- Tangent line `y ↦ 2 * x * y - x ^ 2` to the parabola `y ↦ y ^ 2` at `x`. -/
def tangent (x : ℝ) : Line := ⟨2 * x, -x ^ 2⟩

/-- The tangent line `tangent x` agrees with `x ^ 2` at the tangency point `x`. -/
@[simp] theorem tangent_self (x : ℝ) : tangent x x = x ^ 2 := by grind [tangent, line_mk_apply]

/-- The tangent line `tangent x` lies everywhere at or below `y ^ 2`. -/
theorem tangent_le (x y : ℝ) : tangent x y ≤ y ^ 2 := by
  rw [tangent, line_mk_apply]
  nlinarith [sq_nonneg (y - x)]

/-- Away from the tangency point (`x ≠ y`), `tangent x y` is strictly less than `y ^ 2`. -/
private theorem tangent_lt {x y : ℝ} (hn : x ≠ y) : tangent x y < y ^ 2 := by
  rw [tangent, line_mk_apply]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]

namespace Supported

/-- Every constant function is `Supported` over any `time` assignment. -/
theorem const (time : T → ℝ) (a : ℝ) : Supported time (fun _ => a) :=
  fun _ => ⟨Line.const a, Line.const_apply .., fun _ => (Line.const_apply ..).le⟩

/-- The pointwise sum of two `Supported` functions is `Supported`. -/
theorem add {f g : T → ℝ} (hf : Supported time f) (hg : Supported time g) :
    Supported time (fun t => f t + g t) := fun t =>
  ⟨hf.line t + hg.line t, by simp [touch], fun s => by
    simpa using add_le_add (hf.below t s) (hg.below t s)⟩

/-- Multiplying a `Supported` function by a nonnegative scalar preserves `Supported`. -/
theorem scale {f : T → ℝ} (hf : Supported time f) {a : ℝ} (ha : 0 ≤ a) :
    Supported time (fun t => a * f t) := fun t =>
  ⟨a • hf.line t, by simp [touch], fun s => by
    simpa using mul_le_mul_of_nonneg_left (hf.below t s) ha⟩

/-- The quadratic function `t ↦ (time t) ^ 2` is `Supported` via its tangent lines. -/
theorem square (time : T → ℝ) : Supported time (fun t => (time t) ^ 2) :=
  fun t => ⟨tangent (time t), tangent_self _, fun s => tangent_le _ (time s)⟩

end Supported

/-- Extracts a strictly positive real satisfying a property that holds eventually near `0`. -/
theorem small_positive {p : ℝ → Prop} (hp : ∀ᶠ x in 𝓝 (0 : ℝ), p x) : ∃ x > 0, p x := by
  obtain ⟨r, hr, hh⟩ := Metric.eventually_nhds_iff.mp hp
  exact ⟨r / 2, half_pos hr, hh (by simpa [Real.dist_eq, abs_of_pos hr] using half_lt_self hr)⟩

/-- For `0 < b`, the inequality `x * a < b` holds for all `x` sufficiently close to `0`. -/
theorem eventually_small {a b : ℝ} (hb : 0 < b) : ∀ᶠ x in 𝓝 (0 : ℝ), x * a < b :=
  (continuous_id.mul continuous_const).continuousAt.eventually_lt continuous_const.continuousAt
    (by simpa using hb)

/-- For `0 < a`, the inequality `b < x * a` holds for all sufficiently large `x`. -/
theorem eventually_big {a b : ℝ} (ha : 0 < a) : ∀ᶠ x : ℝ in atTop, b < x * a :=
  (eventually_gt_atTop (b / a)).mono fun _ hh => (div_lt_iff₀ ha).mp hh

/-- On a finite domain with injective `time`, a sufficiently small perturbation `a * f` of a
strictly positive parabola `R * (time t) ^ 2` remains `Supported`. -/
theorem perturb_square [Finite T] (hi : Function.Injective time) {R : ℝ} (hr : 0 < R) (f : T → ℝ) :
    ∀ᶠ a in 𝓝 (0 : ℝ), Supported time (fun t => R * (time t) ^ 2 + a * f t) :=
  (eventually_all.mpr fun t => eventually_all.mpr fun s => open Classical in
    if hn : t = s then Eventually.of_forall fun _ => by simp [hn]
    else (eventually_small (a := f t - f s)
      (mul_pos hr (sub_pos.mpr (tangent_lt (hi.ne hn))))).mono fun _ h => h.le).mono
    fun a ha t =>
      ⟨R • tangent (time t) + Line.const (a * f t), by simp, fun s => by
        simp only [Line.add_apply, Line.smul_apply, Line.const_apply]
        linarith [ha t s]⟩

/-- On a finite domain with injective `time`, adding `a * ((time t) ^ 2 - 1)` for sufficiently
large `a` turns any function `f` into a `Supported` function. -/
theorem big_square [Finite T] (hi : Function.Injective time) (f : T → ℝ) :
    ∀ᶠ a : ℝ in atTop, Supported time (fun t => a * ((time t) ^ 2 - 1) + f t) :=
  (eventually_all.mpr fun t => eventually_all.mpr fun s => open Classical in
    if hn : t = s then Eventually.of_forall fun _ => by simp [hn]
    else (eventually_big (b := f t - f s) (sub_pos.mpr (tangent_lt (hi.ne hn)))).mono
      fun _ h => h.le).mono fun a ha t =>
    ⟨a • tangent (time t) + Line.const (f t - a), by
      simp only [Line.add_apply, Line.smul_apply, Line.const_apply, tangent_self]
      ring,
    fun s => by
      simp only [Line.add_apply, Line.smul_apply, Line.const_apply]
      linarith [ha t s]⟩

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
    fun j => by
      let left := {t | block t ≤ j}
      let right := {t | j < block t}
      by_cases hl : ¬left.Nonempty
      · obtain ⟨m, hm⟩ := (Set.finite_range time).bddBelow
        exact ⟨m - 1, fun t ht => (hl ⟨t, ht⟩).elim,
          fun t _ => by linarith [hm (mem_range_self t)]⟩
      by_cases hr : ¬right.Nonempty
      · obtain ⟨m, hm⟩ := (Set.finite_range time).bddAbove
        exact ⟨m + 1, fun t _ => by linarith [hm (mem_range_self t)],
          fun t ht => (hr ⟨t, ht⟩).elim⟩
      obtain ⟨s, hs, hmax⟩ := left.toFinite.exists_maximalFor time left (not_not.mp hl)
      obtain ⟨t, ht, hmin⟩ := right.toFinite.exists_minimalFor time right (not_not.mp hr)
      obtain ⟨x, hx, hy⟩ := exists_between (ho s t (lt_of_le_of_lt hs ht))
      exact ⟨x, fun u hu => lt_of_le_of_lt (le_of_not_gt fun hh => hh.not_ge (hmax hu hh.le)) hx,
        fun u hu => lt_of_lt_of_le hy (le_of_not_gt fun hh => hh.not_ge (hmin hu hh.le))⟩
  choose sep hl hr using hs
  refine ⟨⟨staircase sep, rfl, fun t j hn => ?_⟩⟩
  let f := fun n => staircase sep n (time t)
  have step (n : ℕ) : f (n + 1) = f n + time t - sep n := by
    unfold f
    rw [staircase, Line.add_apply, line_mk_apply]
    ring
  rcases lt_or_gt_of_ne hn with hh | hh
  · suffices ∀ n, j + 1 ≤ n → n ≤ block t → f j < f n from this _ hh le_rfl
    intro n hn
    exact Nat.le_induction (fun h => by linarith [step j, hr j t h])
      (fun k _ ih h => by linarith [ih (by omega), step k, hr k t h]) n hn
  · exact Nat.le_induction (m := block t + 1)
      (by linarith [step (block t), hl (block t) t le_rfl])
      (fun n hn ih => (by linarith [step n, hl n t (by omega)] : f (n + 1) < f n).trans ih)
      j hh

end Carrier
end Cslib.Polyhedra.Hirsch.Layer
