/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipe

/-!
# Reindexing local recipe fields

A route assigns each new address an optional field number. A missing field contributes
an empty word. The scalar bank, hidden choice, local maps and old outputs are unchanged.
`Represents.rekey` transports a witness when the route agrees with the typed decoder.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

namespace PreparedContraction

variable {V E W F K : Type} [Finite V] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W}
  {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K} {first : V → W}
  {A : W → Type} {k : ℕ} {scalar : Fin k → K}

/-- Keep the numbering of the unchanged maps when rekeying. -/
def ScalarBank.rekey {eval : PreparedContraction N M first A} {v : W} {A' : W → Type}
    (bank : eval.ScalarBank v scalar) (key : ∀ v, A v → A' v)
    (decode : ∀ v, A' v → Option (A v)) : (eval.rekey key decode).ScalarBank v scalar :=
  ⟨bank.number, bank.value_eq⟩

/-- Recover the original numbering from a bank on the rekeyed contraction. -/
def ScalarBank.unrekey {eval : PreparedContraction N M first A} {v : W} {A' : W → Type}
    {key : ∀ v, A v → A' v} {decode : ∀ v, A' v → Option (A v)}
    (bank : (eval.rekey key decode).ScalarBank v scalar) : eval.ScalarBank v scalar :=
  ⟨bank.number, bank.value_eq⟩

end PreparedContraction

namespace Recipe

namespace LocalRecipe

/-- Reindex the fields of a recipe: new field `i` copies field `p` for `route[i] = some p`
and is empty for `route[i] = none`. -/
def rekey (R : LocalRecipe) (route : List (Option ℕ)) : LocalRecipe where
  hidden := R.hidden
  fields := route.map fun o => o.elim [] (R.fields.getD · [])
  maps := R.maps
  oldOut := R.oldOut

@[simp] theorem length_rekey_fields (R : LocalRecipe) (route : List (Option ℕ)) :
    (R.rekey route).fields.length = route.length :=
  List.length_map ..

end LocalRecipe

section Transport

open PreparedContraction LocalRecipe

variable {V E W F K : Type} [Finite V] [CommSemiring K]
  {src dst : E → V} {src' dst' : F → W}
  {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K} {place : V → W}
  {A A' : W → Type} {k : ℕ} {scalar : Fin k → K}
  {eval : PreparedContraction N M place A} {v : W} {bank : eval.ScalarBank v scalar}
  {recOf : ((e : F) → BitString (M.width e)) → List Bool}
  {lowerRec : {u : V // place u = v} → ((e : E) → BitString (N.width e)) → List Bool}

/-- **Recipes of rekeyed contractions.** If `R` represents `eval`, and the route copies to the
new number of every decoded key the old number of its old key (and nothing to an added key),
then the rekeyed recipe represents the rekeyed contraction. -/
def Represents.rekey {R : LocalRecipe} {order : A v ≃ Fin R.fields.length}
    {owners : {u : V // place u = v} ≃ Fin R.oldOut.length}
    (r : Represents R eval v bank recOf lowerRec order owners)
    (key : ∀ v, A v → A' v) (decode : ∀ v, A' v → Option (A v)) {route : List (Option ℕ)}
    {order' : A' v ≃ Fin (R.rekey route).fields.length}
    (hroute : ∀ a', route[(order' a' : ℕ)]? = some ((decode v a').map fun a => (order a : ℕ))) :
    Represents (R.rekey route) (eval.rekey key decode) v (bank.rekey key decode) recOf lowerRec
      order' owners where
  word := r.word
  field z bits a' := by
    have hget : (R.rekey route).fields[order' a'] =
        ((decode v a').map fun a => (order a : ℕ)).elim [] (R.fields.getD · []) := by
      apply Option.some.inj
      rw [Fin.getElem_fin, ← List.getElem?_eq_getElem (order' a').isLt]
      change (route.map _)[(order' a' : ℕ)]? = _
      rw [List.getElem?_map, hroute]
      rfl
    rw [hget]
    cases hd : decode v a' with
    | none => simp [sourceWord, PreparedContraction.rekey, hd, Src.readAll]
    | some a =>
      have hw : (eval.rekey key decode).sourceWord v z bits a' = eval.sourceWord v z bits a := by
        simp only [sourceWord, PreparedContraction.rekey, hd, Option.bind_some]
      rw [hw, r.field z bits a]
      simp only [Option.map_some, Option.elim_some, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (order a).isLt, Option.getD_some, Fin.getElem_fin]
      rfl
  «admit» z bits := r.admit z bits
  count z bits := r.count z bits
  old z bits u := r.old z bits u

end Transport

end Recipe

end Cslib.Circuits.Frontier.ShrinkPacking
