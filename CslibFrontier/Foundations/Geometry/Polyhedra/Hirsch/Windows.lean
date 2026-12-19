/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Overlay
import CslibFrontier.Tactic.LinarithCast
public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Nesting

/-!
# Disjoint overlay windows and work episodes

Constructs the three disjoint overlay window families indexed by `Cslib.Polyhedra.Hirsch.Kind`
(`some false` for early clock, `some true` for late clock, `none` for resource) inside `(1/4, 3/4)`
for the nested crossing construction of [OpenAI2026Hirsch]. Each index `idx : Fin count` occupies a
slot of width `16` on the rescaled time axis `32 * count * (t - 1/4)`, placing the three kinds at
offsets `2`, `6`, and `10` so their influence zones are pairwise disjoint across all `(kind, idx)`
and each kind's local window maps linearly onto `[0, 1]` inside the outer work episode.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Kind`, `Cslib.Polyhedra.Hirsch.Kind.position`: overlay window kind
  (early clock, late clock, or resource) and its intra-slot offset (`2`, `6`, or `10`).
* `Cslib.Polyhedra.Hirsch.Windows.center`, `Cslib.Polyhedra.Hirsch.Windows.place`,
  `Cslib.Polyhedra.Hirsch.Windows.atPos`: rescaled window centers, `Placement` structure, and
  inverse axis map.
* `Cslib.Polyhedra.Hirsch.Windows.start`, `Cslib.Polyhedra.Hirsch.Windows.stop`,
  `Cslib.Polyhedra.Hirsch.Windows.work`: outer work-episode endpoints and the resulting `Episodes`
  family in `(1/4, 3/4)`.
* `Cslib.Polyhedra.Hirsch.Windows.left`, `Cslib.Polyhedra.Hirsch.Windows.right`: endpoints of the
  local `[0, 1]`-window for a given `(kind, idx)`.

## Main results

* `Cslib.Polyhedra.Hirsch.Windows.separated`, `Cslib.Polyhedra.Hirsch.Windows.disjoint`: centers
  for distinct `(kind, idx)` pairs are separated by at least `4`, so their influence zones are
  pairwise disjoint.
* `Cslib.Polyhedra.Hirsch.Windows.increasing`, `Cslib.Polyhedra.Hirsch.Windows.start_gt`,
  `Cslib.Polyhedra.Hirsch.Windows.stop_lt`, `Cslib.Polyhedra.Hirsch.Windows.bounds`: strict
  monotonicity of `atPos` and nesting of `[left, right]` inside `[start, stop] ⊆ (1/4, 3/4)`.
* `Cslib.Polyhedra.Hirsch.Windows.local_left`, `Cslib.Polyhedra.Hirsch.Windows.local_right`,
  `Cslib.Polyhedra.Hirsch.Windows.in_window`: exact local-time endpoints `0` and `1` and inclusion
  of `[left, right]` in `Placement.window`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Windows` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch

/-- Overlay window kind: `some false` for the early clock, `some true` for the late clock, and
`none` for the lower resource overlay. -/
abbrev Kind := Option Bool

/-- Intra-slot offset (`2`, `6`, or `10`) assigned to each overlay `Kind`. -/
def Kind.position : Kind → ℝ
  | some false => 2
  | some true => 6
  | none => 10

/-- Every `Kind.position` lies in `[2, 10]`. -/
private theorem Kind.bounds (kind : Kind) : 2 ≤ kind.position ∧ kind.position ≤ 10 := by
  rcases kind with _ | (_ | _) <;> norm_num [position]

namespace Windows

variable {count : ℕ} (hc : 0 < count)

/-- Center `16 * idx + kind.position` of window `(kind, idx)` on the rescaled axis. -/
def center (kind : Kind) (idx : Fin count) := 16 * (idx.val : ℝ) + kind.position

/-- Distinct `(kind, idx)` pairs have rescaled centers separated by at least `4`. -/
theorem separated {kind other : Kind} {idx pos : Fin count} (hn : (kind, idx) ≠ (other, pos)) :
    4 ≤ |center kind idx - center other pos| := by
  unfold center
  obtain ⟨hl, hu⟩ := kind.bounds
  obtain ⟨hl', hu'⟩ := other.bounds
  rcases lt_trichotomy idx pos with hh | rfl | hh
  · rw [le_abs]
    right
    cast_linarith [Fin.lt_def.mp hh]
  · rcases kind with _ | (_ | _) <;> rcases other with _ | (_ | _) <;>
      simp_all [Kind.position] <;> norm_num
  · rw [le_abs]
    left
    cast_linarith [Fin.lt_def.mp hh]

/-- `Placement` of `count` windows for `kind` at speed `32 * count` and centers `center kind`. -/
def place (kind : Kind) : Placement (Fin count) where
  speed := 32 * count
  positive := by positivity
  center := center kind
  separated := fun hn => separated (fun he => hn (Prod.mk.inj he).2)

/-- Influence zones of `place hc` are pairwise disjoint across all `(kind, idx)` pairs. -/
theorem disjoint {kind other : Kind} {idx pos : Fin count} {time : ℝ}
    (hf : time ∈ (place hc kind).influence idx) (hl : time ∈ (place hc other).influence pos) :
    (kind, idx) = (other, pos) := by
  by_contra hn
  have he := separated hn
  change |32 * (count : ℝ) * (time - 1 / 4) - center kind idx| < 1 at hf
  change |32 * (count : ℝ) * (time - 1 / 4) - center other pos| < 1 at hl
  rw [abs_lt] at hf hl
  rcases le_abs.mp he <;> linarith

/-- Inverse of the rescaled axis map: sends axis coordinate `pos` to `1/4 + pos / (32 * count)`. -/
def atPos (count : ℕ) (pos : ℝ) := 1 / 4 + pos / (32 * count)

include hc in
/-- `atPos count` is strictly increasing when `0 < count`. -/
theorem increasing : StrictMono (atPos count) := by
  intro first last hh
  unfold atPos
  gcongr

/-- Evaluating `Placement.axis` at `atPos count pos` recovers `pos`. -/
private theorem axis_at (kind : Kind) (pos : ℝ) : (place hc kind).axis (atPos count pos) = pos := by
  unfold Placement.axis atPos place
  dsimp only
  field_simp
  ring

/-- Left endpoint of the `idx`-th outer work window. -/
def start (idx : Fin count) := atPos count (16 * idx.val + 1)
/-- Right endpoint of the `idx`-th outer work window. -/
def stop (idx : Fin count) := atPos count (16 * idx.val + 13)

/-- Every work window starts strictly after `1 / 4`. -/
theorem start_gt (idx : Fin count) : 1 / 4 < start idx := by
  have hp := idx.isLt
  unfold start atPos
  have : 0 < count := by omega
  exact lt_add_of_pos_right _ (by positivity)

/-- Every work window ends strictly before `3 / 4`. -/
theorem stop_lt (idx : Fin count) : stop idx < 3 / 4 := by
  have hp : (idx.val : ℝ) + 1 ≤ count := by exact_mod_cast idx.isLt
  have hh : 0 < (count : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) idx.val]
  unfold stop atPos
  have he : (16 * (idx.val : ℝ) + 13) / (32 * count) < 1 / 2 :=
    (div_lt_iff₀ (by positivity)).mpr (by linarith)
  linarith

/-- The `count` outer work intervals `[start idx, stop idx]` packaged as an `Episodes count`. -/
def work : Episodes count where
  left := start
  right := stop
  positive idx := lt_trans (by norm_num) (start_gt idx)
  interior idx := lt_trans (stop_lt idx) (by norm_num)
  width idx := increasing hc (by linarith)
  ordered := by
    intro first last hh
    have he : (first.val : ℝ) + 1 ≤ last.val := by exact_mod_cast hh
    exact increasing hc (by linarith)

variable (kind : Kind) (idx : Fin count)

/-- Left endpoint of the local window for `(kind, idx)`. -/
def left := atPos count (center kind idx - 1 / 4)
/-- Right endpoint of the local window for `(kind, idx)`. -/
def right := atPos count (center kind idx + 1 / 4)

include hc in
/-- The local window `[left kind idx, right kind idx]` is nondegenerate and lies inside
`[start idx, stop idx]`. -/
theorem bounds : start idx ≤ left kind idx ∧ left kind idx < right kind idx ∧
    right kind idx ≤ stop idx := by
  obtain ⟨hl, hu⟩ := kind.bounds
  exact ⟨(increasing hc (by unfold center; linarith)).le, increasing hc (by linarith),
    (increasing hc (by unfold center; linarith)).le⟩

/-- Local time at `left kind idx` equals `0`. -/
theorem local_left : (place hc kind).localTime idx (left kind idx) = 0 := by
  rw [Placement.localTime, left, axis_at]
  change 2 * (center kind idx - 1 / 4 - center kind idx) + 1 / 2 = 0
  ring

/-- Local time at `right kind idx` equals `1`. -/
theorem local_right : (place hc kind).localTime idx (right kind idx) = 1 := by
  rw [Placement.localTime, right, axis_at]
  change 2 * (center kind idx + 1 / 4 - center kind idx) + 1 / 2 = 1
  ring

/-- Every point of `[left kind idx, right kind idx]` lies in `(place hc kind).window idx`. -/
theorem in_window {time : ℝ} (ht : time ∈ Icc (left kind idx) (right kind idx)) :
    time ∈ (place hc kind).window idx := by
  have hm : Monotone (place hc kind).axis := by
    intro first last hh
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hh _) (place hc kind).positive.le
  have hl := hm ht.1
  have hr := hm ht.2
  rw [left, axis_at] at hl
  rw [right, axis_at] at hr
  change |(place hc kind).axis time - center kind idx| ≤ 1 / 4
  rw [abs_le]
  constructor <;> linarith

end Windows
end Cslib.Polyhedra.Hirsch
