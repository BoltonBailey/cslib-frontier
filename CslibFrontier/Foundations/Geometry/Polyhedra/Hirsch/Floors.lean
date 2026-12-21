/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Straightening

/-!
# Piecewise-linear floor envelopes for episode phases

Constructs the convex piecewise-linear floor functions `Cslib.Polyhedra.Hirsch.Floors.value` that
encode early/late phase transitions across all episodes and buckets in [OpenAI2026Hirsch]. On an
`Episodes count` sequence, affine carrier functions (`Episodes.carrier`) isolate each episode by a
margin of at least `1`, while per-phase affine ramps (`Phases.ramp`) switch from nonpositive to
nonnegative between `earlyEnd` and `lateStart`, so the pointwise maximum reduces on each episode to
its local base plus the positive part of its ramp.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Episodes.carrier`: affine episode-isolating carrier function built from
  positive-gap slopes.
* `Cslib.Polyhedra.Hirsch.Phases.ramp`: affine ramp function taking nonpositive values on the early
  phase and nonnegative values on the late phase, shifted by `1` on the `true` side.
* `Cslib.Polyhedra.Hirsch.Floors`: scaling parameters certifying episode isolation and ramp bounds
  over `[0, 1]`.
* `Cslib.Polyhedra.Hirsch.Floors.base`, `Cslib.Polyhedra.Hirsch.Floors.piece`,
  `Cslib.Polyhedra.Hirsch.Floors.value`: base lines, individual affine pieces, and their pointwise
  maximum floor envelope.

## Main results

* `Cslib.Polyhedra.Hirsch.Phases.ramp_early`, `Cslib.Polyhedra.Hirsch.Phases.ramp_late`: sign of
  `Phases.ramp` in the early and late phases.
* `Cslib.Polyhedra.Hirsch.Floors.exists_floors`: every episode sequence and phase family admits a
  `Floors` structure.
* `Cslib.Polyhedra.Hirsch.Floors.affine`: each floor piece is an affine function of time.
* `Cslib.Polyhedra.Hirsch.Floors.lower`, `Cslib.Polyhedra.Hirsch.Floors.upper`: uniform lower bound
  `1` and finite upper bound `cap ≥ 1` on `[0, 1]`.
* `Cslib.Polyhedra.Hirsch.Floors.on_episode`: exact localization of `Floors.value` on episode `idx`
  to `base idx time + max 0 ((phase idx bucket).ramp side time)`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Floors` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch

/-- Every real-valued function on a finite type admits an upper bound at least `1`. -/
private theorem finite_bddAbove_one {ι : Type*} [Finite ι] (f : ι → ℝ) :
    ∃ M ≥ 1, ∀ i, f i ≤ M := by
  obtain ⟨M, hM⟩ := (Set.finite_range f).bddAbove
  exact ⟨max 1 M, le_max_left .., fun i => (hM (mem_range_self i)).trans (le_max_right ..)⟩

namespace Episodes

variable {count : ℕ} (ep : Episodes count)

/-- Affine carrier function for episode `idx`, summing `scale * (time - ep.right pos) - 1` over all
earlier episodes `pos < idx`. -/
def carrier (scale : ℝ) (idx : Fin count) (time : ℝ) :=
  ∑ pos : Fin count, if pos < idx then scale * (time - ep.right pos) - 1 else 0

/-- `ep.carrier scale idx` is an affine function of `time`. -/
private theorem carrier_affine (scale : ℝ) (idx : Fin count) (time : ℝ) :
    (ep.carrier scale idx 1 - ep.carrier scale idx 0) * time + ep.carrier scale idx 0 =
      ep.carrier scale idx time := by
  simp only [carrier, ← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by split <;> ring

/-- On episode `idx`, `ep.carrier scale idx` exceeds every other episode's carrier by at least `1`.
-/
private theorem carrier_dominates {scale : ℝ} (hs : 0 < scale)
    (hg : ∀ first last, first < last → 2 ≤ scale * (ep.left last - ep.right first))
    {idx other : Fin count} (hn : idx ≠ other) {time : ℝ}
      (ht : time ∈ Icc (ep.left idx) (ep.right idx)) :
    1 ≤ ep.carrier scale idx time - ep.carrier scale other time := by
  have hl (pos : Fin count) (hp : pos < idx) : 1 ≤ scale * (time - ep.right pos) - 1 := by
    nlinarith [hg _ _ hp, ht.1]
  have hr (pos : Fin count) (hp : idx ≤ pos) : scale * (time - ep.right pos) - 1 ≤ -1 := by
    nlinarith [hp.eq_or_lt.elim (· ▸ ht.2) fun h =>
      ht.2.trans ((ep.ordered h).trans (ep.width pos)).le]
  rw [carrier, carrier, ← Finset.sum_sub_distrib]
  rcases lt_or_gt_of_ne hn with h | h
  · exact le_trans (by simp only [h, lt_irrefl, ↓reduceIte]; linarith [hr idx le_rfl])
      (Finset.single_le_sum (fun pos _ => by grind [hl pos, hr pos]) (Finset.mem_univ idx))
  · exact le_trans (by simpa [h] using hl other h)
      (Finset.single_le_sum (fun pos _ => by grind [hl pos, hr pos]) (Finset.mem_univ other))

end Episodes

namespace Phases

/-- Affine ramp interpolating across `[ph.earlyEnd, ph.lateStart]`, shifted down by `1` on the
`true` side so the two sides differ by `1` on the late phase. -/
def ramp (ph : Phases) (side : Bool) (time : ℝ) :=
  (time - ph.earlyEnd) / (ph.lateStart - ph.earlyEnd) - if side then 1 else 0

/-- Both sides of `ph.ramp` are nonpositive throughout the early phase `time ≤ ph.earlyEnd`. -/
theorem ramp_early (ph : Phases) {time : ℝ} (ht : time ≤ ph.earlyEnd) (side : Bool) :
    ph.ramp side time ≤ 0 := by
  cases side <;> simp [ramp] <;>
    linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr ph.ordered.le)]

/-- Both sides of `ph.ramp` are nonnegative throughout the late phase `ph.lateStart ≤ time`. -/
theorem ramp_late (ph : Phases) {time : ℝ} (ht : ph.lateStart ≤ time) (side : Bool) :
    0 ≤ ph.ramp side time := by
  cases side <;> simp [ramp] <;>
    linarith [(one_le_div (sub_pos.mpr ph.ordered)).mpr (sub_le_sub_right ht ph.earlyEnd)]

end Phases

variable {count buckets : ℕ} [NeZero count]

/-- Scaling parameters for constructing isolated piecewise-linear phase floors over `ep` and
`phase`. -/
structure Floors (ep : Episodes count) (phase : Fin count → Fin buckets → Phases) where
  /-- Positive slope factor for the episode carriers. -/
  carrierScale : ℝ
  /-- Positivity of `carrierScale`. -/
  positive : 0 < carrierScale
  /-- Inter-episode gaps scaled by `carrierScale` are at least `2`. -/
  gaps : ∀ first last, first < last → 2 ≤ carrierScale * (ep.left last - ep.right first)
  /-- Uniform upper bound on all phase ramps over `[0, 1]`. -/
  rampBound : ℝ
  /-- Positivity of `rampBound`. -/
  boundPos : 0 < rampBound
  /-- Every phase ramp is bounded above by `rampBound` on `[0, 1]`. -/
  bounded : ∀ idx bucket side time, time ∈ Icc (0 : ℝ) 1 →
    (phase idx bucket).ramp side time ≤ rampBound

namespace Floors

variable {ep : Episodes count} {phase : Fin count → Fin buckets → Phases}

omit [NeZero count] in
/-- Every episode sequence and phase family admits a `Floors` parameter witness. -/
theorem exists_floors (ep : Episodes count) (phase : Fin count → Fin buckets → Phases) :
    Nonempty (Floors ep phase) := by
  obtain ⟨scale, hs, hg⟩ := finite_bddAbove_one
    fun p : Fin count × Fin count => 2 / (ep.left p.2 - ep.right p.1)
  obtain ⟨cap, hc, hb⟩ := finite_bddAbove_one
    fun p : Fin count × Fin buckets => (phase p.1 p.2).ramp false 1
  refine ⟨⟨scale, by linarith, fun first last hh =>
    (div_le_iff₀ (sub_pos.mpr (ep.ordered hh))).mp (hg (first, last)),
    cap, by linarith, fun idx bucket side time ht => le_trans ?_ (hb (idx, bucket))⟩⟩
  have := div_le_div_of_nonneg_right (sub_le_sub_right ht.2 (phase idx bucket).earlyEnd)
    (sub_nonneg.mpr (phase idx bucket).ordered.le)
  cases side <;> simp only [Phases.ramp, Bool.false_eq_true, ↓reduceIte] <;> linarith

variable (floors : Floors ep phase)

/-- Episode-`idx` baseline `1 + rampBound * carrier`, dominating other episodes by at least
`rampBound`. -/
def base (idx : Fin count) (time : ℝ) :=
    1 + floors.rampBound * ep.carrier floors.carrierScale idx time

/-- Individual affine floor piece indexed by `(episode, includeRamp)`. -/
def piece (bucket : Fin buckets) (side : Bool) (pos : Fin count × Bool) (time : ℝ) :=
  floors.base pos.1 time + if pos.2 then (phase pos.1 bucket).ramp side time else 0

omit [NeZero count] in
/-- Every `floors.piece` is an affine function of `time`. -/
theorem affine (bucket side pos time) :
    (floors.piece bucket side pos 1 - floors.piece bucket side pos 0) * time +
      floors.piece bucket side pos 0 = floors.piece bucket side pos time := by
  simp only [piece, base, ← ep.carrier_affine floors.carrierScale pos.1 time, Phases.ramp,
    div_eq_mul_inv]
  split <;> ring

/-- Convex piecewise-linear floor value defined as the maximum over all affine pieces. -/
def value (bucket : Fin buckets) (side : Bool) (time : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun pos => floors.piece bucket side pos time)

/-- Every floor value is at least `1` everywhere. -/
theorem lower (bucket side time) : 1 ≤ floors.value bucket side time := by
  have hh : floors.piece bucket side (0, false) time ≤ floors.value bucket side time :=
    Finset.le_sup' (fun pos => floors.piece bucket side pos time) (Finset.mem_univ (0, false))
  simpa [piece, base, Episodes.carrier] using hh

/-- Existence of a uniform cap `cap ≥ 1` bounding `floors.value` across all buckets, sides, and
times in `[0, 1]`. -/
theorem upper :
    ∃ cap ≥ 1, ∀ bucket side time, time ∈ Icc (0 : ℝ) 1 →
      floors.value bucket side time ≤ cap := by
  obtain ⟨cap, hc, hb⟩ := finite_bddAbove_one fun p : Fin buckets × Bool × (Fin count × Bool) =>
    max (floors.piece p.1 p.2.1 p.2.2 0) (floors.piece p.1 p.2.1 p.2.2 1)
  refine ⟨cap, hc, fun bucket side time ht => Finset.sup'_le _ _ fun pos _ => ?_⟩
  rw [← floors.affine bucket side pos time]
  nlinarith [ht.1, ht.2, (le_max_left ..).trans (hb (bucket, side, pos)),
    (le_max_right ..).trans (hb (bucket, side, pos))]

/-- On episode `idx`, only the `idx`-th pieces attain the maximum, so `floors.value` equals
`floors.base idx time + max 0 ((phase idx bucket).ramp side time)`. -/
theorem on_episode (idx bucket side) {time : ℝ} (ht : time ∈ Icc (ep.left idx) (ep.right idx)) :
    floors.value bucket side time =
      floors.base idx time + max 0 ((phase idx bucket).ramp side time) := by
  refine le_antisymm (Finset.sup'_le _ _ fun ⟨other, tag⟩ _ => ?_)
    ((add_max (floors.base idx time) 0 _).symm ▸ max_le
      (Finset.le_sup' (fun pos => floors.piece bucket side pos time) (Finset.mem_univ (idx, false)))
      (Finset.le_sup' (fun pos => floors.piece bucket side pos time) (Finset.mem_univ (idx, true))))
  rcases eq_or_ne idx other with rfl | hn
  · cases tag <;> simp [piece]
  have hb := floors.bounded other bucket side time
    ⟨(ep.positive idx).le.trans ht.1, ht.2.trans (ep.interior idx).le⟩
  cases tag <;> simp only [piece, base, Bool.false_eq_true, ↓reduceIte] <;>
    nlinarith [ep.carrier_dominates floors.positive floors.gaps hn ht, floors.boundPos,
      le_max_left 0 ((phase idx bucket).ramp side time)]

end Floors
end Cslib.Polyhedra.Hirsch
