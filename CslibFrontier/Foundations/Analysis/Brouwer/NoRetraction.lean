/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Topology/MetricSpace/Brouwer.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import CslibFrontier.Foundations.Analysis.Kakutani
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Piecewise

/-!
# The no-retraction theorem

A compact set `K` with nonempty interior in a real normed space does not retract onto its frontier:
no map that is continuous on `K` sends `K` into `frontier K` and fixes every point of `frontier K`.

We obtain this as a direct corollary of a stronger covering property
(`Cslib.Brouwer.subset_image_of_eqOn_frontier`): any continuous map on a compact set `K` that fixes
`frontier K` pointwise covers `K`. Given `y ∈ interior K`, compactness and nonempty interior yield a
compact closed ball around `y`, from which `FiniteDimensional.of_isCompact_closedBall` derives
`FiniteDimensional ℝ E` locally; extending `f` by `id` outside `K` (`continuous_if`) then yields a
surjection via `Cslib.Brouwer.surjective_of_eq_id_off_bounded`.

## Main results

* `Cslib.Brouwer.subset_image_of_eqOn_frontier`: any continuous map on a compact set `K` fixing
  `frontier K` pointwise covers `K`.
* `Cslib.Brouwer.not_exists_retraction_frontier`: the no-retraction theorem for compact sets with
  nonempty interior.
* `Cslib.Brouwer.not_exists_retraction_sphere`: a closed ball of positive radius does not retract
  onto its sphere.
-/

public section

open Set Function Metric Topology

namespace Cslib.Brouwer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Any continuous map defined on a compact set `K` in a real normed space that fixes `frontier K`
pointwise covers `K`. -/
theorem subset_image_of_eqOn_frontier {K : Set E} (hcomp : IsCompact K) {f : E → E}
    (hc : ContinuousOn f K) (hfix : ∀ x ∈ frontier K, f x = x) : K ⊆ f '' K := by
  classical
  intro y hy
  by_cases hyi : y ∈ interior K
  · obtain ⟨ε, hε, hball⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hyi)
    have : FiniteDimensional ℝ E := FiniteDimensional.of_isCompact_closedBall ℝ hε
      (hcomp.of_isClosed_subset isClosed_closedBall hball)
    let g : E → E := fun x => if x ∈ K then f x else x
    have hg : Continuous g := continuous_if (fun x hx => hfix x (by simpa using hx))
      (by simpa [hcomp.isClosed.closure_eq] using hc) continuousOn_id
    obtain ⟨x, hx⟩ :=
      surjective_of_eq_id_off_bounded hcomp.isBounded hg (fun _ hz => ite_eq_right hz) y
    by_cases hxK : x ∈ K
    · exact ⟨x, hxK, by simpa [g, hxK] using hx⟩
    · have hxy : x = y := by simpa [g, hxK] using hx
      exact absurd (hxy ▸ hy) hxK
  · exact ⟨y, hy, hfix y ⟨subset_closure hy, hyi⟩⟩

/-- **No-retraction theorem**: a compact set with nonempty interior in a real normed space does not
retract onto its frontier. -/
theorem not_exists_retraction_frontier {K : Set E} (hcomp : IsCompact K)
    (hint : (interior K).Nonempty) :
    ¬ ∃ r : E → E, ContinuousOn r K ∧ MapsTo r K (frontier K) ∧ ∀ x ∈ frontier K, r x = x := by
  rintro ⟨r, hr, hmaps, hfix⟩
  obtain ⟨c, hc⟩ := hint
  obtain ⟨x, hx, hrx⟩ := subset_image_of_eqOn_frontier hcomp hr hfix (interior_subset hc)
  exact (hmaps hx).2 (hrx ▸ hc)

/-- A closed ball of positive radius in a finite-dimensional real normed space does not retract onto
its sphere. -/
theorem not_exists_retraction_sphere [FiniteDimensional ℝ E] (c : E) {R : ℝ} (hR : 0 < R) :
    ¬ ∃ r : E → E, ContinuousOn r (closedBall c R) ∧ MapsTo r (closedBall c R) (sphere c R) ∧
      ∀ x ∈ sphere c R, r x = x := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  rw [← frontier_closedBall c hR.ne']
  exact not_exists_retraction_frontier (isCompact_closedBall c R)
    ⟨c, ball_subset_interior_closedBall (mem_ball_self hR)⟩

end Cslib.Brouwer
