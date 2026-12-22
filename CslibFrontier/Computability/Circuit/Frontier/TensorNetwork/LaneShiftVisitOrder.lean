/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationGuessBits
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftBlockWords

/-!
# Lane translations in visit order

## Main definitions

* `wordShift` moves the shrinking prefix and the refresh suffix by their row permutations.

## Main results

* `visitOrder_selectionShift` identifies the resulting read at every word address.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open RefreshNumbering

variable {K D : Type} [Fintype D] (T : BlockTables K D)

/-- Reindex both arrays of the visit, transporting the refresh permutation through
the regrouping of the refresh length in `stageTapes`. -/
@[expose] def wordShift (r n : ℕ) (t : BitString r) : Equiv.Perm (Fin (headWords T r n)) :=
  let rows := rowsPerm T.port r T.degrees n (refreshLaneEmbed T.port r t)
  let regions := ((Equiv.refl (Fin (beforeRefresh T.degrees n))).prodCongr
    (BitString.equivFin r)).trans finProdFinEquiv
  let eq : beforeRefresh T.degrees n * 2 ^ r * (2 ^ T.port * Fintype.card D) =
      T.nextBases n * 2 ^ r * Fintype.card D := by
    unfold BlockTables.nextBases
    ac_rfl
  let a := rowWordShift (Equiv.refl _) 8 rows
  let b := (finCongr eq).permCongr
    (rowWordShift regions (2 ^ T.port * Fintype.card D) (shiftNum t))
  finSumFinEquiv.permCongr (Equiv.sumCongr a b)

private theorem append_move {a b c : ℕ} (eq : b = c)
    {x y : (Fin a → ℕ) × (Fin b → ℕ)}
    {f : Equiv.Perm (Fin a)} {g : Equiv.Perm (Fin b)}
    (h : y = (x.1 ∘ f, x.2 ∘ g)) :
    Fin.append y.1 (y.2 ∘ (finCongr eq).symm) =
      Fin.append x.1 (x.2 ∘ (finCongr eq).symm) ∘
        finSumFinEquiv.permCongr (Equiv.sumCongr f ((finCongr eq).permCongr g)) := by
  subst c y
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [Equiv.permCongr_apply, Equiv.sumCongr_apply]

/-- Translating a selection acts by a permutation independent of the edge numbering
and the values of all words, including on candidates that fail admission. -/
theorem visitOrder_selectionShift (e : D ≃ Fin (Fintype.card D)) (r n : ℕ)
    (t : BitString r) (w : T.SelectionTape n r) :
    visitOrder T e r n (T.selectionShift t w) = visitOrder T e r n w ∘ wordShift T r n t := by
  have size : beforeRefresh T.degrees n * 2 ^ r * (2 ^ T.port * Fintype.card D) =
      T.nextBases n * 2 ^ r * Fintype.card D := by
    unfold BlockTables.nextBases
    ac_rfl
  exact append_move size (blockTapeEquiv_selectionShift T e t w)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
