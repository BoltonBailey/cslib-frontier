/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Envelopes

/-!
# Lifted carriers, block patching, and shift schedules

Builds quadratically bent carrier lifts (`Cslib.Polyhedra.Hirsch.Layer.Carrier.lift`) and proves
that within-block affine lower envelopes patch into globally `Supported` envelopes after adding a
sufficiently scaled lift (`Cslib.Polyhedra.Hirsch.Layer.Carrier.patch`). Packages scaled, bent
carriers into the layer shift structure `Cslib.Polyhedra.Hirsch.Layer.Shift` of [OpenAI2026Hirsch].

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Carrier.val`, `Cslib.Polyhedra.Hirsch.Layer.Carrier.lift`,
  `Cslib.Polyhedra.Hirsch.Layer.Carrier.extend`: carrier envelope values, quadratically bent lifts,
  and lifted supporting lines.
* `Cslib.Polyhedra.Hirsch.Layer.Shift`: scaled and quadratically bent `Carrier` with curvature
  bounded by `size / 200`.
* `Cslib.Polyhedra.Hirsch.Layer.Shift.val`, `Cslib.Polyhedra.Hirsch.Layer.Shift.line`: pointwise
  shift values and scaled block lines of a `Shift`.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.Carrier.supported`: nonnegatively scaled and bent carrier lifts are
  `Supported`.
* `Cslib.Polyhedra.Hirsch.Layer.Carrier.extend_touch`,
  `Cslib.Polyhedra.Hirsch.Layer.Carrier.extend_le`,
  `Cslib.Polyhedra.Hirsch.Layer.Carrier.extend_lt`: touching, global upper-bound, and strict
  cross-block separation properties of `Carrier.extend`.
* `Cslib.Polyhedra.Hirsch.Layer.Carrier.patch`: patches within-block supporting lines into a global
  `Supported` envelope by adding a large multiple of `c.lift a R`.
* `Cslib.Polyhedra.Hirsch.Layer.Shift.value`, `Cslib.Polyhedra.Hirsch.Layer.Shift.supported`,
  `Cslib.Polyhedra.Hirsch.Layer.Shift.zero`, `Cslib.Polyhedra.Hirsch.Layer.Shift.perturb`:
  block-quadratic decomposition, support, zero-block vanishing, and perturbation stability of
  `Shift`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Carriers` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace Cslib.Polyhedra.Hirsch.Layer

variable {T : Type*} {time : T → ℝ} {block : T → ℕ}

namespace Carrier

variable (c : Carrier time block)

/-- Evaluates the carrier's winning block line `c.line (block t)` at `time t`. -/
def val (t : T) := c.line (block t) (time t)

/-- The carrier envelope `c.val` is `Supported` over `time`. -/
private theorem support : Supported time c.val := by
  refine fun t => ⟨c.line (block t), rfl, fun s => ?_⟩
  by_cases he : block t = block s
  · rw [he]
    rfl
  · exact (c.highest s _ he).le

/-- Combines a scaled carrier envelope `scale * c.val t` with a quadratic term
`bend * (time t) ^ 2`. -/
def lift (scale bend : ℝ) (t : T) := scale * c.val t + bend * (time t) ^ 2

/-- For nonnegative `a` and `R`, the lifted carrier `c.lift a R` is `Supported`. -/
theorem supported {a R : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ R) : Supported time (c.lift a R) :=
  (c.support.scale ha).add ((Supported.square time).scale hr)

/-- Adds `w • (a • c.line (block t) + R • tangent (time t))` to a local affine line `f` at `t`. -/
def extend (a R w : ℝ) (t : T) (f : Line) :=
  f + w • (a • c.line (block t) + R • tangent (time t))

/-- At `time t`, the extended line equals `f (time t) + w * c.lift a R t`. -/
theorem extend_touch (a R w : ℝ) (t : T) (f : Line) :
    c.extend a R w t f (time t) = f (time t) + w * c.lift a R t := by
  simp [extend, lift, val]

/-- For nonnegative `a`, `R`, and `w`, `c.extend a R w t f` stays at or below
`f (time s) + w * c.lift a R s` at every point `s`. -/
theorem extend_le {a R w : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ R) (hw : 0 ≤ w) (t s : T) (f : Line) :
    c.extend a R w t f (time s) ≤ f (time s) + w * c.lift a R s := by
  simp only [extend, Line.add_apply, Line.smul_apply, lift, val]
  refine add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left ?_ ha) (mul_le_mul_of_nonneg_left ?_ hr)) hw) _
  · by_cases he : block t = block s
    · rw [he]
    · exact (c.highest s _ he).le
  · exact tangent_le ..

/-- Across distinct blocks (`block t ≠ block s`), for `w > 0` and sufficiently large `a`,
`c.extend a R w t f (time s)` drops strictly below `v + w * c.lift a R s`. -/
theorem extend_lt {R w : ℝ} (hr : 0 ≤ R) (hw : 0 < w) {t s : T} (hn : block t ≠ block s)
    (f : Line) (v : ℝ) :
    ∀ᶠ a : ℝ in atTop, c.extend a R w t f (time s) < v + w * c.lift a R s := by
  have hh := mul_pos hw (sub_pos.mpr (c.highest s _ hn))
  filter_upwards [eventually_big (b := f (time s) - v) hh] with a ha
  simp only [extend, Line.add_apply, Line.smul_apply, lift, val]
  linarith [mul_le_mul_of_nonneg_left (tangent_le (time t) (time s)) (mul_nonneg hw.le hr)]

/-- On a finite domain, any function supported by affine lines within each block becomes globally
`Supported` after adding `w * c.lift a R` for sufficiently large `a`. -/
theorem patch [Finite T] {R w : ℝ} (hr : 0 ≤ R) (hw : 0 < w) (value : T → ℝ)
    (hs : ∀ t, ∃ f : Line, f (time t) = value t ∧ ∀ s, block s = block t → f (time s) ≤ value s) :
    ∀ᶠ a : ℝ in atTop, Supported time (fun t => value t + w * c.lift a R t) := by
  apply eventually_all.mpr
  intro t
  obtain ⟨f, hf, hl⟩ := hs t
  have ev : ∀ᶠ a : ℝ in atTop, ∀ s, c.extend a R w t f (time s) ≤ value s + w * c.lift a R s := by
    apply eventually_all.mpr
    intro s
    by_cases he : block s = block t
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
      exact (c.extend_le ha hr hw.le t s f).trans (add_le_add_left (hl s he) _)
    · exact (c.extend_lt hr hw (Ne.symm he) f (value s)).mono (fun _ h => h.le)
  filter_upwards [ev] with a ha
  exact ⟨c.extend a R w t f, (c.extend_touch a R w t f).trans (by rw [hf]), ha⟩

end Carrier

/-- Scaled and quadratically bent `Carrier` with curvature bounded by `size / 200`, providing the
shift schedule for a layer. -/
structure Shift (time : T → ℝ) (block : T → ℕ) (size : ℝ) where
  /-- Underlying block-separating `Carrier`. -/
  carrier : Carrier time block
  /-- Positive scale factor multiplying the carrier lines. -/
  scale : ℝ
  /-- Nonnegative quadratic curvature coefficient. -/
  bend : ℝ
  /-- Positivity of `scale`. -/
  scalePos : 0 < scale
  /-- Nonnegativity of `bend`. -/
  bendPos : 0 ≤ bend
  /-- Upper bound `bend ≤ size / 200` controlling the quadratic perturbation size. -/
  small : bend ≤ size / 200

namespace Shift

variable {size : ℝ} (s : Shift time block size)

/-- Pointwise shift values `s.carrier.lift s.scale s.bend`. -/
def val := s.carrier.lift s.scale s.bend

/-- Scaled affine line `s.scale • s.carrier.line n` associated to block `n`. -/
def line (n : ℕ) := s.scale • s.carrier.line n

/-- Decomposes `s.val t` into its block-linear term `s.line (block t) (time t)` plus
`s.bend * (time t) ^ 2`. -/
theorem value (t : T) : s.val t = s.line (block t) (time t) + s.bend * (time t) ^ 2 := by
  simp [val, Carrier.lift, Carrier.val, line]

/-- Every `Shift`'s value function `s.val` is `Supported` over `time`. -/
theorem supported : Supported time s.val := s.carrier.supported s.scalePos.le s.bendPos

/-- When `s.bend = 0`, the shift `s.val t` vanishes on every point in block `0`. -/
theorem zero (hz : s.bend = 0) (t : T) (ht : block t = 0) : s.val t = 0 := by
  simp [value, hz, ht, line, s.carrier.zero]

/-- On a finite domain with injective `time` and `0 < s.bend`, adding `a * f` to `s.val` stays
`Supported` for all sufficiently small `a`. -/
theorem perturb [Finite T] (hi : Function.Injective time) (hb : 0 < s.bend) (f : T → ℝ) :
    ∀ᶠ a in 𝓝 (0 : ℝ), Supported time (fun t => s.val t + a * f t) := by
  filter_upwards [perturb_square hi hb f] with a ha
  simpa only [val, Carrier.lift, add_assoc] using (s.carrier.support.scale s.scalePos.le).add ha

end Shift
end Cslib.Polyhedra.Hirsch.Layer
