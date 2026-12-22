/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeRekey

/-!
# Routing rekeyed fields by their physical numbers

Build the route from a decoder and two numberings. The same route works
at a different position whenever corresponding keys decode to the same
old field number, including the case of a missing field.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

namespace LocalRecipe

/-- List the old field numbers in the new address order, preserving missing keys. -/
@[expose] def rekeyRoute {X Y : Type} {n : ℕ} (decode : X → Option Y)
    (order : X ≃ Fin n) (number : Y → ℕ) : List (Option ℕ) :=
  List.ofFn fun i => (decode (order.symm i)).map number

/-- The decoded field numbers determine the route across different address types. -/
theorem rekeyRoute_eq {X Y X' Y' : Type} {n n' : ℕ}
    {decode : X → Option Y} {decode' : X' → Option Y'}
    {order : X ≃ Fin n} {order' : X' ≃ Fin n'} {number : Y → ℕ} {number' : Y' → ℕ}
    (e : X ≃ X') (index : ∀ x, (order' (e x)).val = (order x).val)
    (fields : ∀ x, (decode' (e x)).map number' = (decode x).map number) :
    rekeyRoute decode' order' number' = rekeyRoute decode order number := by
  obtain rfl : n' = n := Fin.equiv_iff_eq.mp ⟨order'.symm.trans (e.symm.trans order)⟩
  refine congrArg List.ofFn (funext fun i => ?_)
  have h : order'.symm i = e (order.symm i) :=
    order'.symm_apply_eq.mpr (Fin.ext (by rw [index, Equiv.apply_symm_apply]))
  rw [h, fields]

end LocalRecipe

open PreparedContraction LocalRecipe

variable {V E W F K : Type} [Finite V] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W}
  {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K} {place : V → W}
  {A A' : W → Type} {k : ℕ} {scalar : Fin k → K}
  {eval : PreparedContraction N M place A} {v : W} {bank : eval.ScalarBank v scalar}
  {recOf : ((e : F) → BitString (M.width e)) → List Bool}
  {lowerRec : {u : V // place u = v} → ((e : E) → BitString (N.width e)) → List Bool}

/-- Construct the rekeyed representation from the new order without a route hypothesis. -/
@[expose] def Represents.rekeyOfOrders {R : LocalRecipe} {order : A v ≃ Fin R.fields.length}
    {owners : {u : V // place u = v} ≃ Fin R.oldOut.length}
    (r : Represents R eval v bank recOf lowerRec order owners)
    (key : ∀ v, A v → A' v) (decode : ∀ v, A' v → Option (A v))
    {n : ℕ} (order' : A' v ≃ Fin n) :
    let route := rekeyRoute (decode v) order' (fun a => order a)
    Represents (R.rekey route) (eval.rekey key decode) v (bank.rekey key decode) recOf lowerRec
      (order'.trans (finCongr (by simp [route, rekeyRoute]))) owners := by
  intro route
  refine r.rekey key decode fun x => ?_
  change route[(order' x : ℕ)]? = _
  simp [route, rekeyRoute]

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
