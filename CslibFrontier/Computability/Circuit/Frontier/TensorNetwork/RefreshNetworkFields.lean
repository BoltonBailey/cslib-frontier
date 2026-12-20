/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshPhysicalSlots

/-!
# Independent exterior fields at the refreshed ports

Group the old half-wires by the position of their original tensor. Each position
keeps its whole tensor coefficient, evaluated on all of its own half-wires.
Group the new edge assignments into external bundles and internal expander
strings. The zero-width padding has a unique assignment.

## Main definitions

* `oldSite` and `oldTarget` give the endpoints of each old dart.
* `BundlePlan.Half` groups the arguments of `BundlePlan.oldAssignment` at one port.
* `BundlePlan.halfAssignments` and `BundlePlan.physicalAssignments` regroup the two
  families of assignments before and after a refresh.

## Main results

* `BundlePlan.oldCoefficient_shared` recovers the coefficient on matching half-wires
  using `BundlePlan.arriving`.
* `BundlePlan.localEnds_eq` computes `BundlePlan.localEnds` on a global assignment.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.PortRefresh

/-- The source block and physical source port of a split old dart. -/
abbrev oldSite {X J : Type*} : (X × J) × J → X × J
  | ((x, _), j) => (x, j)

/-- The target block and physical arrival port of a split old dart. -/
abbrev oldTarget {X J : Type*} (base : Equiv.Perm (X × J)) (arrival : X × J → Equiv.Perm J) :
    (X × J) × J → X × J
  | (e, j) => ((base e).1, arrival e j)

end Cslib.Circuits.Frontier.PortRefresh

namespace Cslib.Circuits.Frontier.PortRefresh.BundlePlan

open Finset RotationMap SixPartyLayout

variable {X K : Type*} {D : Type} {n pad : ℕ} (P : BundlePlan X n)

/-- The complete outgoing and incoming half-wire arguments of the old tensor at a port. -/
abbrev Half (v : X × Fin n) :=
  ((k : Fin n) → BitString (P.width (v.1, k) v.2)) ×
    ((k : Fin n) → BitString (P.width (P.base.symm (v.1, k))
      ((P.arrival (P.base.symm (v.1, k))).symm v.2)))

/-- All half-wire assignments are obtained by grouping them at their original vertices. -/
def halfAssignments : P.OutFields × P.InFields ≃ ((v : X × Fin n) → P.Half v) where
  toFun := fun h v => (fun k => h.1 (v.1, k) v.2, fun k => h.2 (P.base.symm (v.1, k)) v.2)
  invFun h := (fun e j => (h (e.1, j)).1 e.2,
    fun e j => cast (congrArg (fun a => BitString (P.width a ((P.arrival a).symm j)))
      (P.base.symm_apply_apply e)) ((h ((P.base e).1, j)).2 (P.base e).2))
  left_inv := by
    rintro ⟨out, inc⟩
    refine Prod.ext rfl (funext fun e => funext fun j => ?_)
    apply eq_of_heq
    exact (cast_heq _ _).trans (congr_arg_heq (fun a => inc a j) (P.base.symm_apply_apply e))
  right_inv := by
    intro h
    funext v
    refine Prod.ext rfl (funext fun k => ?_)
    let e := P.base.symm (v.1, k)
    let f (a : X × Fin n) := (h (a.1, v.2)).2 a.2
    let bits (a : X × Fin n) := BitString (P.width a ((P.arrival a).symm v.2))
    change cast (congrArg bits (P.base.symm_apply_apply e)) (f (P.base e)) =
      f (v.1, k)
    apply eq_of_heq
    exact (cast_heq _ _).trans (congr_arg_heq f (P.base.apply_symm_apply (v.1, k)))

/-- Arriving half-wires in the order induced by an old shared edge assignment. -/
def arriving (b : P.OutFields) : P.InFields := fun e j => b e ((P.arrival e).symm j)

/-- Present the old incident half-wires as an assignment, filling other darts with zero. -/
def oldAssignment [DecidableEq X] (v : X × Fin n) (h : P.Half v) :
    (a : (X × Fin n) × Fin n) → BitString (P.width a.1 a.2) :=
  fun ((x, k), j) =>
    let edge := (x, k)
    let dart := (edge, j)
    if he : v = oldSite dart then (he ▸ h : P.Half (oldSite dart)).1 k
    else if he : v = oldTarget P.base P.arrival dart then
      let destination := (he ▸ h : P.Half (oldTarget P.base P.arrival dart))
      let arriving := P.arrival edge j
      let length (e : X × Fin n) := P.width e ((P.arrival e).symm arriving)
      let field := cast (congrArg (fun e => BitString (length e)) (P.base.symm_apply_apply edge))
        (destination.2 (P.base edge).2)
      cast (congrArg (fun j => BitString (P.width edge j))
        ((P.arrival edge).symm_apply_apply j)) field
    else fun _ => false

/-- Read the entire original tensor on the independent incident half-wires. -/
def oldCoefficient [DecidableEq X]
    (tensor : (X × Fin n) → (((a : (X × Fin n) × Fin n) → BitString (P.width a.1 a.2))) → K)
    (v : X × Fin n) (h : P.Half v) : K :=
  tensor v (P.oldAssignment v h)

/-- For matching exterior half-wires, locality recovers the old coefficient. -/
theorem oldCoefficient_shared [DecidableEq X]
    (tensor : (X × Fin n) → (((a : (X × Fin n) × Fin n) → BitString (P.width a.1 a.2))) → K)
    (locality : ∀ v a b,
      (∀ e, oldSite e = v ∨ oldTarget P.base P.arrival e = v → a e = b e) →
        tensor v a = tensor v b)
    (v : X × Fin n) (b : P.OutFields) :
    P.oldCoefficient tensor v (P.halfAssignments (b, P.arriving b) v) =
      tensor v (fun a => b a.1 a.2) := by
  rw [oldCoefficient]
  apply locality
  rintro ⟨⟨x, k⟩, j⟩ he
  dsimp only [oldAssignment]
  let e := (x, k)
  by_cases h : v = oldSite (e, j)
  · rw [dite_eq_left h]
    cases h
    rfl
  · rw [dite_eq_right h]
    have h' : v = oldTarget P.base P.arrival (e, j) := (he.resolve_left (Ne.symm h)).symm
    rw [dite_eq_left h']
    cases h'
    dsimp only [halfAssignments, arriving, oldTarget]
    apply eq_of_heq
    refine (cast_heq _ _).trans ((cast_heq _ _).trans ?_)
    exact (congr_arg_heq (fun a => b a ((P.arrival a).symm (P.arrival e j)))
      (P.base.symm_apply_apply e)).trans
        (congr_arg_heq (fun k => b e k) ((P.arrival e).symm_apply_apply j))

/-- Exterior coordinates at one port. The two old arrays supply the source halves
of the dense ties. The two incident external bundles supply the destination halves. -/
def localEnds (v : X × Fin n) (h : P.Half v)
    (out : BitString (∑ j, P.width v j))
    (inc : BitString (∑ j, P.width (P.base.symm v) j)) :
    PartyTensor.WireEnds tieSrc tieDst (P.blockWidth v.1) v.2 := by
  rintro ⟨t, j, k⟩ l
  by_cases hl : l.val = 0
  · have hj : j = v.2 := by simpa [hl, tieSrc] using l.property
    subst j
    by_cases ht : t = 0
    · simpa only [blockWidth, ite_eq_left ht] using h.1 k
    · simpa only [blockWidth, ite_eq_right ht] using h.2 k
  · have hl' : l.val = 1 := Fin.eq_one_of_ne_zero l.val hl
    have hk : k = v.2 := by simpa [hl', tieDst] using l.property
    subst k
    by_cases ht : t = 0
    · simpa only [blockWidth, ite_eq_left ht] using sliceFields (P.width v) out j
    · simpa only [blockWidth, ite_eq_right ht] using
        destinationSegment (P.arrival (P.base.symm v)) (P.width (P.base.symm v)) inc j

/-- Reading the local half-wires and the two incident bundles gives the exact
exterior field of the dense block kernel. -/
theorem localEnds_eq (out : P.OutFields) (inc : P.InFields) (b : P.Bundles) (v : X × Fin n) :
    P.localEnds v (P.halfAssignments (out, inc) v) (b v) (b (P.base.symm v)) =
      P.blockEnds out inc b v.1 v.2 := by
  obtain ⟨x, v⟩ := v
  funext a l
  obtain ⟨t, j, k⟩ := a
  obtain ⟨l, hl⟩ := l
  fin_cases l
  · change j = v at hl
    subst j
    fin_cases t <;> rfl
  · change k = v at hl
    subst k
    fin_cases t <;> rfl

/-- An assignment to restored darts consists of the external bundles and the
independent arrays on the expander arcs at the separate blocks. -/
def physicalAssignments (w : X → Fin n × D → ℕ) :
    ((e : (X × Fin n) × Slot D pad) → BitString (P.slotWidth w e)) ≃
      (P.Bundles × ((x : X) → (e : Fin n × D) → BitString (w x e))) where
  toFun z := (fun e => z (e, .inl ()), fun x e => z ((x, e.1), .inr (.inl e.2)))
  invFun h
    | (e, .inl ()) => h.1 e
    | ((x, j), .inr (.inl i)) => h.2 x (j, i)
    | (_, .inr (.inr _)) => fun _ => false
  left_inv := by
    intro z
    funext a
    obtain ⟨⟨x, j⟩, _ | i | t⟩ := a
    · rfl
    · rfl
    · funext b
      exact Fin.elim0 b
  right_inv := fun _ => rfl

end Cslib.Circuits.Frontier.PortRefresh.BundlePlan
