/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeStage
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipeSelectors
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartyEntryKey
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PaddedSliceLists
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# A tabulated map for one party of a shrinking grid

`partyMap` uses an incident field order, a padded demand field and the
numerical labels of the base table. `encodes_partyMap` derives the decoder
contract from reads of those fields.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe.MapSpec

open SixPartyLayout ShrinkGrid

variable {K : Type} (S : ShrinkGrid K) {u : ℕ} (z : Demand → Fin (S.resolution + 1))
  (v : PayloadVector u (S.shape z).bound) {p : Party} {m : ℕ} (inc : Fin m ≃ Incident p)
  (supply : Fin m → ℕ) (demand : ℕ) (number : S.PartyParameters z → ℕ)

/-- Use all eight supplies for the payload checks, but only incident supplies for the key. -/
@[expose] def partyMap : MapSpec where
  copies := u
  headerBits := S.power
  selectors := (S.shape z).count
  anchor := inc.symm (SixPartyLayout.anchor p)
  supply := List.ofFn supply
  widths := List.ofFn fun i => List.ofFn fun sel => (S.shape z).width sel (inc i).val
  checks := List.ofFn fun i =>
    (List.ofFn fun sel => (S.shape z).width sel (supplyOrder i), (v (supplyOrder i)).val)
  demand := demand
  chunk := targetWidth (fun e => S.power * (z e).val) p
  table := List.ofFn fun sel => List.ofFn fun t =>
    number (decodeEntryKey (S.shape z).width (fun e => S.power * (z e).val) inc sel t)

/-- Reading the incident words and the padded demand suffices for correct admission and labels. -/
theorem encodes_partyMap (fields : List (List Piece)) (env : Env)
    (old : Demand → ℕ) (x : BitString (targetWidth old p))
    (input : SourceFields (fun e => u * S.power + (v e).val) p)
    (hs : ∀ i, Src.readAll env (fieldSrc fields (fields.getD (supply i) [])) =
      List.ofFn (input (inc i)))
    (hd : Src.readAll env (fieldSrc fields (fields.getD demand [])) =
      List.ofFn (BitString.zeroExtend
        (d' := u * targetWidth (fun e => S.power * (z e).val) p) x)) :
    ((partyMap S z v inc supply demand number).toSelectorMap fields).Encodes
      (S.partyEntryLabels old z v p x input) number env := by
  refine SelectorMap.encodes_partyEntryLabels S old z v p x input _ _ number inc
    rfl rfl rfl ?_ rfl ?_ ?_ ?_ ?_
  · simp only [SelectorMap.supplyBits, toSelectorMap, partyMap, List.map_ofFn]
    exact congrArg List.ofFn (funext hs)
  · intro i sel
    simp only [toSelectorMap, partyMap, List.getD_ofFn]
  · intro c
    simp only [toSelectorMap, partyMap, List.mem_ofFn]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨e, rfl⟩
      exact ⟨supplyOrder.symm e, by simp⟩
  · intro i
    let width := targetWidth (fun e => S.power * (z e).val) p
    have len : u * width = ∑ _ : Fin u, width := by simp
    have padded := hd.trans
      (congrArg (fun n => List.ofFn (BitString.zeroExtend (d' := n) x)) len)
    simp only [toSelectorMap, partyMap]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt,
      Option.map_some, Option.getD_some]
    unfold Src.readAll at padded ⊢
    rw [List.map_take, List.map_drop, padded]
    exact drop_take_ofFn_const _ i
  · intro sel src o
    simp only [toSelectorMap, partyMap, List.getD_ofFn]
    exact getD_entryKey _ _ inc sel number 0 src o

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe.MapSpec
