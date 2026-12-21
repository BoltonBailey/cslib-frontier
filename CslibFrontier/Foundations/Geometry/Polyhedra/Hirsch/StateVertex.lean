/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Signatures

/-!
# Perturbation stability and pinned vertices of layer cut polyhedra

Proves the vertex-approximation lemma for nonnegative cut polyhedra in [OpenAI2026Hirsch].
When a feasible point `x` in `region cuts` is `Pinned` at tolerance `tol`—meaning every direction
vanishing on coordinates `≤ tol` and on active cuts is zero—sufficiently small `tol` guarantees a
nearby extreme point `y` of `region cuts` that zeroes all small coordinates of `x` and vanishes
only where `x` is already below `eps`.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Layer.Values`, `Cslib.Polyhedra.Hirsch.Layer.dot`: `Fin V`-indexed real
  coordinate vectors and their standard inner-product linear functional.
* `Cslib.Polyhedra.Hirsch.Layer.region`: inequality system on `Values V` combining coordinate
  nonnegativity `0 ≤ x l` with linear cuts `1 ≤ dot c x`.
* `Cslib.Polyhedra.Hirsch.Layer.Pinned`: approximate vertex condition requiring active cuts and
  coordinates `≤ tol` to determine the point uniquely.

## Main results

* `Cslib.Polyhedra.Hirsch.Layer.mem_region`: membership characterization for `(region cuts).body`.
* `Cslib.Polyhedra.Hirsch.Layer.pinned_vertex`: any sufficiently tightly `Pinned` feasible point
  of `region cuts` is approximated by an extreme point preserving small zero coordinates.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.StateVertex` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace Cslib.Polyhedra.InequalitySystem

open Cslib.Polyhedra.Hirsch

variable {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Finite R] (sys : InequalitySystem E R)

/-- For any sufficiently small perturbation of `sys.rhs`, every extreme point of the perturbed
system lies within `eps` of an extreme point of `sys` that retains all of its active rows. -/
private theorem nearby_vertices {eps : ℝ} (he : 0 < eps) :
    ∀ᶠ rhs in 𝓝 sys.rhs, ∀ x ∈ (sys.assign rhs).body.extremePoints ℝ,
      ∃ y ∈ sys.body.extremePoints ℝ,
        (sys.assign rhs).active x ⊆ sys.active y ∧ dist x y < eps := by
  let := Fintype.ofFinite R
  have near : ∀ᶠ rhs in 𝓝 sys.rhs, ∀ rows : Set R, sys.directions rows = ⊥ →
      ∀ x y, rows ⊆ (sys.assign rhs).active x → rows ⊆ sys.active y → dist x y < eps :=
    eventually_all.mpr fun rows => open Classical in
      if hd : sys.directions rows = ⊥ then
        let ⟨solve, hs⟩ := sys.determining rows hd
        (solve.continuous_of_finiteDimensional.continuousAt.eventually
          (Metric.ball_mem_nhds (solve sys.rhs) he)).mono fun rhs hh _ x y hx hy => by
            rwa [← hs rhs x hx, ← hs sys.rhs y hy]
      else Eventually.of_forall fun _ hh => (hd hh).elim
  filter_upwards [near, sys.stable_patterns sys.rhs] with rhs hn hh x hx
  have hd : sys.directions ((sys.assign rhs).active x) = ⊥ := (vertex_iff hx.1).mp hx
  obtain ⟨y, hy, ha⟩ := hh _ hd ⟨x, hx.1, Subset.rfl⟩
  exact ⟨y, (vertex_iff hy).mpr (le_bot_iff.mp fun dir hv =>
    hd ▸ (mem_directions _).mpr fun row hr => (mem_directions _).mp hv row (ha hr)),
    ha, hn _ hd x y Subset.rfl ha⟩

end Cslib.Polyhedra.InequalitySystem

namespace Cslib.Polyhedra.Hirsch

namespace Layer

variable {V : ℕ}

/-- Real coordinate vectors indexed by `Fin V` for a single layer state. -/
abbrev Values (V : ℕ) := Vec (Fin V)

/-- Standard inner-product linear functional `z ↦ ∑ l, c l * z l` on `Values V`. -/
def dot (c : Values V) : Values V →ₗ[ℝ] ℝ where
  toFun z := ∑ l, c l * z l
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.mul_sum, mul_left_comm]

/-- Inequality system on `Values V` enforcing `0 ≤ x l` for all `l` and `1 ≤ dot c x` for every
`c ∈ cuts`. -/
def region (cuts : Finset (Values V)) : InequalitySystem (Values V) (Fin V ⊕ ↥cuts) where
  normal := Sum.elim LinearMap.proj (fun c => dot c.val)
  rhs := Sum.elim (fun _ => 0) (fun _ => 1)

/-- A vector lies in `(region cuts).body` iff all coordinates are nonnegative and every cut
evaluates to at least `1`. -/
theorem mem_region {cuts : Finset (Values V)} {x : Values V} :
    x ∈ (region cuts).body ↔ (∀ l, 0 ≤ x l) ∧ ∀ c ∈ cuts, 1 ≤ dot c x :=
  ⟨fun hx => ⟨fun l => hx (.inl l), fun c hc => hx (.inr ⟨c, hc⟩)⟩,
    fun ⟨hl, hc⟩ => fun | .inl l => hl l | .inr c => hc _ c.property⟩

/-- Approximate vertex condition: every direction vanishing on coordinates with `x l ≤ tol` and
on tight cuts `dot c x = 1` must be zero. -/
def Pinned (cuts : Finset (Values V)) (x : Values V) (tol : ℝ) : Prop :=
  ∀ dir : Values V, (∀ l, x l ≤ tol → dir l = 0) →
    (∀ c ∈ cuts, dot c x = 1 → dot c dir = 0) → dir = 0

/-- For every `eps > 0`, there is `tau > 0` such that any feasible `x` pinned at tolerance
`tol ≤ tau` admits an extreme point `y` of `region cuts` with `y l = 0` whenever `x l ≤ tol` and
`x l < eps` whenever `y l = 0`. -/
theorem pinned_vertex (cuts : Finset (Values V)) {eps : ℝ} (he : 0 < eps) :
    ∃ tau > 0, ∀ tol ≤ tau, ∀ x ∈ (region cuts).body, Pinned cuts x tol →
      ∃ y ∈ (region cuts).body.extremePoints ℝ,
        (∀ l, x l ≤ tol → y l = 0) ∧ ∀ l, y l = 0 → x l < eps := by
  classical
  let sys := region cuts
  obtain ⟨rad, hr, hn⟩ := Metric.eventually_nhds_iff.mp (sys.nearby_vertices he)
  refine ⟨rad / 2, half_pos hr, fun tol ht x hx hp => ?_⟩
  let rhs : Fin V ⊕ ↥cuts → ℝ := Sum.elim (fun l => if x l ≤ tol then x l else 0) (fun _ => 1)
  have close : dist rhs sys.rhs < rad := (dist_pi_lt_iff hr).mpr fun
    | .inl l => if h : x l ≤ tol then by
        simpa [rhs, sys, region, h, Real.dist_eq, abs_of_nonneg ((mem_region.mp hx).1 l)] using
          show x l < rad by linarith
      else by simpa [rhs, sys, region, h]
    | .inr _ => by simpa [rhs, sys, region]
  let raised := sys.assign rhs
  have feas : x ∈ raised.body := fun
    | .inl l => by
      simp only [raised, InequalitySystem.assign, rhs, sys, region, Sum.elim_inl,
        LinearMap.proj_apply]
      exact if h : x l ≤ tol then by simp [h] else by simpa [h] using (mem_region.mp hx).1 l
    | .inr c => hx (.inr c)
  have small : ∀ l, x l ≤ tol → Sum.inl l ∈ raised.active x := fun l hl => by
    simp [InequalitySystem.active, raised, InequalitySystem.assign, rhs, sys, region, hl]
  have vert : x ∈ raised.body.extremePoints ℝ :=
    (InequalitySystem.vertex_iff feas).mpr <| le_bot_iff.mp fun dir hd =>
      have hh := raised.mem_directions.mp hd
      hp dir (fun l hl => hh _ (small l hl)) (fun c hc he => hh (.inr ⟨c, hc⟩) he)
  obtain ⟨y, hy, ha, hd⟩ := hn close x vert
  exact ⟨y, hy, fun l hl => ha (small l hl), fun l hl => by
    simpa [Real.dist_eq, hl, abs_of_nonneg ((mem_region.mp hx).1 l)] using
      (dist_pi_lt_iff he).mp hd l⟩

end Layer
end Cslib.Polyhedra.Hirsch
