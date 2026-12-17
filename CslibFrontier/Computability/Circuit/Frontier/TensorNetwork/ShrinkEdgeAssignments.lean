/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkVertexTensors

/-!
# The old tensor network on shared edge strings

Before a shrinking step, each old vertex tensor reads its own copy of the strings on its outgoing
and incoming darts (`Geometry.OldArgs`). The old network sums over these independent half-wire
copies, and for every dart multiplies in the equality indicator `PortRefresh.tie` between the copy
at its source and the copy at its destination. Summing out the indicators leaves one sum over a
single string per dart, which every incident vertex reads. Widths may differ from dart to dart and
may be zero.

## Main definitions

* `Geometry.oldNetwork`: the old network, summed over independent half-wire copies with one
  equality indicator per dart.
* `Geometry.edgeArgs`: the half-wire fields that one vertex reads from a shared string per dart.

## Main results

* `Geometry.oldNetwork_eq_sum_edgeArgs`: the old network is the sum over one string per dart of
  the product of the vertex entries on those strings.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Geometry

open Finset

variable {X T L : Type*} {d : ℕ} {G : Geometry X T L d} (w : Dart X T L d → ℕ)

/-- The half-wire fields that the old vertex `u` reads when every dart carries one shared
string: its outgoing fields are the strings of its own darts, and its incoming fields are the
strings of the darts that `G.move` sends to its slots. -/
def edgeArgs (bits : (e : Dart X T L d) → BitString (w e)) (u : OldPosition X T L d) :
    G.OldArgs w u :=
  (fun i => bits (incidentDart u i), fun i => bits (G.move.symm (incidentDart u i)))

/-- Half-wire fields of all old vertices are a source string and a destination string per dart.
The destination strings are reindexed by `G.move`, so both strings of a dart `e` have width
`w e`. -/
private def pairedAssignments :
    (((e : Dart X T L d) → BitString (w e)) × ((e : Dart X T L d) → BitString (w e))) ≃
      ((u : OldPosition X T L d) → G.OldArgs w u) :=
  ((Equiv.refl _).prodCongr (Equiv.piCongrLeft' (fun e => BitString (w e)) G.move)).trans
    { toFun := fun pair u =>
        (fun i => pair.1 (incidentDart u i), fun i => pair.2 (incidentDart u i))
      invFun := fun x => (srcField x, dstField x)
      left_inv := by rintro ⟨s, t⟩; rfl
      right_inv := fun _ => rfl }

variable [Fintype X] [Fintype T] [Fintype L] [DecidableEq X] [DecidableEq T] [DecidableEq L]
    {R : Type*} [CommSemiring R]

/-- The old tensor network: the sum, over independent half-wire fields of all old vertices, of
the product of their entries times one equality indicator per dart between its source and
destination strings. -/
def oldNetwork (original : (u : OldPosition X T L d) → G.OldArgs w u → R) : R :=
  ∑ x : (u : OldPosition X T L d) → G.OldArgs w u,
    (∏ u, original u (x u)) *
      ∏ e, PortRefresh.tie (srcField x e) (G.move.symm_apply_apply e ▸ dstField x (G.move e))

/-- Summing out the equality indicators leaves one sum over a single string per dart, which
every incident vertex reads. -/
theorem oldNetwork_eq_sum_edgeArgs (original : (u : OldPosition X T L d) → G.OldArgs w u → R) :
    oldNetwork w original =
      ∑ bits : (e : Dart X T L d) → BitString (w e), ∏ u, original u (edgeArgs w bits u) := by
  let fields := (e : Dart X T L d) → BitString (w e)
  let : Fintype fields := inferInstanceAs (Fintype ((e : Dart X T L d) → BitString (w e)))
  let assign : fields × fields ≃ ((u : OldPosition X T L d) → G.OldArgs w u) :=
    pairedAssignments (G := G) w
  let weight (x : (u : OldPosition X T L d) → G.OldArgs w u) := ∏ u, original u (x u)
  unfold oldNetwork
  rw [← assign.sum_comp]
  change (∑ q : fields × fields, weight (assign q) *
    ∏ e, PortRefresh.tie ((assign.symm (assign q)).1 e) ((assign.symm (assign q)).2 e)) = _
  simp_rw [Equiv.symm_apply_apply, PortRefresh.prod_tie]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  have diagonal : weight (assign (b, b)) = ∏ u, original u (edgeArgs w b u) := rfl
  simpa [mul_ite] using diagonal

end Cslib.Circuits.Frontier.ShrinkPacking.Geometry
