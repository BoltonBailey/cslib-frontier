/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

import CslibFrontier.Computability.Complexity.Classes.LogarithmicTimeHierarchy

namespace CslibFrontierTests.LogarithmicTimeHierarchy

open FirstOrder FirstOrder.Language
open Cslib.Circuits.Boolean
open Cslib.Complexity
open Cslib.Logic.FO.Ordered
open Cslib.Logic.WordMSO
open Turing.MultiTapeTM

/-- The formula reads the letter at the canonically named position one. -/
example : {w : List Bool | w[1]? = some true} ∈ LH (Function.Embedding.refl _) := by
  let L := wordLanguage Bool
  let inc : L →ᴸ language L := LHom.sumInl
  refine ⟨Relations.formula₁ (inc.onRelation (wordLanguage.letterSymb true)) (one L), ?_⟩
  intro w hw
  change 2 ≤ w.length at hw
  let : L.Structure (Fin w.length) := wordStructure w
  let : Fact (2 ≤ w.length) := ⟨hw⟩
  change w[1]? = some true ↔ @Sentence.Realize (language L) (Fin w.length) _ _
  unfold Sentence.Realize
  rw [Formula.realize_rel₁, inc.map_onRelation,
    List.getElem?_eq_getElem (show 1 < w.length from hw)]
  change some w[1] = some true ↔
    @Structure.RelMap _ _ (wordStructure w) 1 (wordLanguage.letterSymb true)
      ![(one L).realize default]
  have hOne : (one L).realize (default : Empty → Fin w.length) = ⟨1, hw⟩ :=
    Fin.ext (realize_one_val _)
  simp only [hOne, wordStructure.relMap_letterSymb, Matrix.cons_val_zero, Option.some.injEq]
  rfl

/-- Both `LH ⊆ L` and nonuniform `LH ⊆ AC⁰` apply to the language of words starting with `true`
and to its complement, exercising both short-word polarities where `[false]` and `[true]` have
different answers. -/
example :
    let A : Set (List Bool) := {w | w[0]? = some true}
    ([] ∉ A ∧ [false] ∉ A ∧ [true] ∈ A) ∧
    (A ∈ L encBits ∧ A ∈ AC0) ∧
    ([] ∈ Aᶜ ∧ [false] ∈ Aᶜ ∧ [true] ∉ Aᶜ) ∧
    (Aᶜ ∈ L encBits ∧ Aᶜ ∈ AC0) := by
  intro A
  have hA : A ∈ LH encBits := by
    let L := wordLanguage Bool
    refine ⟨Relations.formula₁ ((LHom.sumInl : L →ᴸ language L).onRelation
      (wordLanguage.letterSymb true)) (zero L), fun w hw => ?_⟩
    change 2 ≤ w.length at hw
    let : L.Structure (Fin w.length) := wordStructure w
    let : Fact (2 ≤ w.length) := ⟨hw⟩
    have hZero : (zero L).realize (default : Empty → Fin w.length) = ⟨0, by omega⟩ :=
      Fin.ext (realize_zero_val _)
    change w[0]? = some true ↔ @Sentence.Realize (language L) (Fin w.length) _ _
    rw [Sentence.Realize, Formula.realize_rel₁, LHom.map_onRelation,
      List.getElem?_eq_getElem (show 0 < w.length by omega)]
    simp [hZero, wordStructure.relMap_letterSymb]
  exact ⟨by simp [A], ⟨LH_subset_L hA, LH_subset_AC0 hA⟩, by simp [A],
    ⟨LH_subset_L (compl_mem_LH hA), LH_subset_AC0 (compl_mem_LH hA)⟩⟩

/-- Both inclusions apply when the defining sentence is unsatisfiable on lengths `≥ 2` while the
language still separates `[false]` and `[true]`. -/
example : ([false] ∉ ({[true]} : Set (List Bool)) ∧ [true] ∈ ({[true]} : Set (List Bool))) ∧
    ({[true]} : Set (List Bool)) ∈ L encBits ∧
    ({[true]} : Set (List Bool)) ∈ AC0 := by
  have hmem : ({[true]} : Set (List Bool)) ∈ LH encBits := by
    refine ⟨⊥, fun w hw => ?_⟩
    change 2 ≤ w.length at hw
    have hne : w ≠ [true] := fun h => by subst h; simp at hw
    exact iff_of_false hne Formula.realize_bot.mp
  exact ⟨by simp, LH_subset_L hmem, LH_subset_AC0 hmem⟩

end CslibFrontierTests.LogarithmicTimeHierarchy
