/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeMaps
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipePieces

/-!
# Assembling a recipe from independently numbered pieces

Both shrinking and refresh prove a field read at a numeric address, an
encoding for each typed map and an output read for each owner. Construct
the ordered lists once and transfer these three facts to their list indices.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

variable {V E W F K : Type} [Finite V] [CommSemiring K] {src dst : E → V} {src' dst' : F → W}
  {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K} {place : V → W} {A : W → Type}
  {k : ℕ} {scalar : Fin k → K}
  (eval : PreparedContraction N M place A) (v : W) (bank : eval.ScalarBank v scalar)
  {recOf : ((e : F) → BitString (M.width e)) → List Bool}
  {lowerRec : {u : V // place u = v} → ((e : E) → BitString (N.width e)) → List Bool}
  {h m o : ℕ} (fields : List (List Piece)) (order : A v ≃ Fin fields.length)
  (maps : eval.Map v → SelectorMap) (mapOrder : eval.Map v ≃ Fin m)
  (oldOut : {u // place u = v} → List Piece) (owners : {u // place u = v} ≃ Fin o)

local notation "R" => LocalRecipe.mk h (fields.map (fieldSrc fields))
  (List.ofFn fun i => maps (mapOrder.symm i))
  (List.ofFn fun i => fieldSrc fields (oldOut (owners.symm i)))

/-- Assemble a representation directly from addressed reads and pointwise selector encodings. -/
@[expose] def Represents.ofOrderedPieces (word : eval.Hidden v ≃ BitString h)
    (field : ∀ z bits a, Src.readAll (List.ofFn (word z), recOf bits)
      (fieldSrc fields (fields.getD (order a) [])) = List.ofFn (eval.sourceWord v z bits a).2)
    (old : ∀ z bits u, lowerRec u (eval.oldAssignment v z bits u) =
      Src.readAll (List.ofFn (word z), recOf bits) (fieldSrc fields (oldOut u)))
    (each : ∀ z bits i, (maps i).Encodes (eval.selectParameters v z bits i)
      (fun a => (bank.number i a).val) (List.ofFn (word z), recOf bits)) :
    Represents R eval v bank recOf lowerRec
      (order.trans (finCongr (by simp)))
      (owners.trans (finCongr (by simp))) := by
  refine Represents.ofMaps R eval v bank (mapOrder.trans (finCongr (by simp)))
    word ?_ ?_ ?_
  · intro z bits a
    rw [← field, Fin.getElem_fin, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (order a).isLt]
    rfl
  · intro z bits u
    rw [old, Fin.getElem_fin, List.getElem_ofFn]
    congr 3
    exact owners.eq_symm_apply.mpr (Fin.ext rfl)
  · intro z bits i
    rw [Fin.getElem_fin, List.getElem_ofFn]
    convert each z bits i using 2
    exact mapOrder.symm_apply_eq.mpr (Fin.ext rfl)

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
