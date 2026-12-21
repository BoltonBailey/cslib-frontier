/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipe

/-!
# Local recipe representations from selector maps

A selector map encodes one optional family of parameter choices. Given a numbering of all
maps, pointwise agreement determines both admission and the histogram of scalar labels.

## Main results

* `SelectorMap.Encodes` compares a selector map with the typed parameter choices.
* `Represents.ofMaps` combines these checks with the supplied bit and field encodings.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

/-- The selector map `d` decodes the typed selection `sel` on `env`: it admits exactly when
`sel` succeeds, and then its labels are the numbers of the selected parameters in copy order. -/
@[expose] def SelectorMap.Encodes (d : SelectorMap) {P : Type*} {u : ℕ}
    (sel : Option (Fin u → P)) (number : P → ℕ) (env : Env) : Prop :=
  (d.admit env = true ↔ sel.isSome) ∧ ∀ l, sel = some l → d.labels env = List.ofFn (number ∘ l)

section Maps

variable {V E W F K : Type} [Finite V] [CommSemiring K] {src dst : E → V} {src' dst' : F → W}
  {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K} {place : V → W} {A : W → Type}
  {k : ℕ} {scalar : Fin k → K} (R : LocalRecipe) (eval : PreparedContraction N M place A)
  (v : W) (bank : eval.ScalarBank v scalar) (mapOrder : eval.Map v ≃ Fin R.maps.length)
  (z : eval.Hidden v) (bits : (e : F) → BitString (M.width e)) (env : Env)

/-- If every map of the contraction is decoded by its selector map, the recipe admits exactly
when every map selects its parameters. -/
theorem LocalRecipe.admit_iff_of_encodes (each : ∀ m, R.maps[mapOrder m].Encodes
      (eval.selectParameters v z bits m) (fun a => (bank.number m a).val) env) :
    R.admit env = true ↔ ∀ m, (eval.selectParameters v z bits m).isSome := by
  rw [LocalRecipe.admit, List.all_eq_true]
  exact ⟨fun h m => (each m).1.1 (h _ (List.getElem_mem _)), fun h _ hd => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    simpa using (each (mapOrder.symm ⟨i, hi⟩)).1.2 (h _)⟩

/-- If every map of the contraction is decoded by its selector map, then on admission each
scalar occurs among the recipe's labels as often as the dense claim says. -/
theorem LocalRecipe.count_labels_of_encodes (each : ∀ m, R.maps[mapOrder m].Encodes
      (eval.selectParameters v z bits m) (fun a => (bank.number m a).val) env)
    (admit : R.admit env = true) (j : Fin k) :
    (R.labels env).count j.val = eval.claim v bank z bits j := by
  let : Fintype (eval.Map v) := @Fintype.ofFinite _ (eval.mapFinite v)
  have hsome := (R.admit_iff_of_encodes eval v bank mapOrder z bits env each).1 admit
  unfold LocalRecipe.labels PreparedContraction.claim
  rw [List.count_flatMap, show (R.maps.map (List.count j.val ∘ fun d => d.labels env)).sum =
      ∑ i : Fin R.maps.length, (R.maps[i].labels env).count j.val by
    rw [← List.sum_ofFn]
    exact congrArg List.sum (List.ext_getElem (by simp) fun _ _ _ => by simp),
    ← mapOrder.sum_comp]
  refine Finset.sum_congr rfl fun m _ => ?_
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (hsome m)
  rw [(each m).2 l hl, PreparedContraction.occurrenceCount, hl, Option.elim_some,
    SixPartyLayout.exponent, List.count_ofFn]
  simp only [Function.comp_apply, Fin.val_inj]

/-- Build `Represents` from its word, field and old-assignment data when every map of the
contraction is decoded by the selector map at its place in `mapOrder`. -/
@[expose] def Represents.ofMaps
    {recOf : ((e : F) → BitString (M.width e)) → List Bool}
    {lowerRec : {u : V // place u = v} → ((e : E) → BitString (N.width e)) → List Bool}
    {order : A v ≃ Fin R.fields.length} {owners : {u : V // place u = v} ≃ Fin R.oldOut.length}
    (word : eval.Hidden v ≃ BitString R.hidden)
    (field : ∀ z bits a, List.ofFn (eval.sourceWord v z bits a).2 =
      Src.readAll (List.ofFn (word z), recOf bits) R.fields[order a])
    (old : ∀ z bits u, lowerRec u (eval.oldAssignment v z bits u) =
      Src.readAll (List.ofFn (word z), recOf bits) R.oldOut[owners u])
    (each : ∀ z bits m, R.maps[mapOrder m].Encodes (eval.selectParameters v z bits m)
      (fun a => (bank.number m a).val) (List.ofFn (word z), recOf bits)) :
    Represents R eval v bank recOf lowerRec order owners where
  word := word
  field := field
  «admit» z bits := R.admit_iff_of_encodes eval v bank mapOrder z bits _ (each z bits)
  count z bits := R.count_labels_of_encodes eval v bank mapOrder z bits _ (each z bits)
  old := old

end Maps

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
