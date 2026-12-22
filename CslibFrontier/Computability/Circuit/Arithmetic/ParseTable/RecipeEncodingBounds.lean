/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.LocalRecipePolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Tactic.EncLen

/-!
# Encoding length of local recipes

`LocalRecipe.Small` bounds the numeric fields, source indices, list lengths and
encoded tables by a common parameter. Each layer of list framing costs one
additional degree. `length_eLocalRecipe_le` gives the resulting quartic bound.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Turing Turing.MultiTapeTM

/-- A framed list of at most `S` entries, each at most `c * (S + 1) ^ k` long. -/
private theorem length_encList_le_pow {α : Type} (enc : α ↪ List Bool) {l : List α} {S c k : ℕ}
    (hl : l.length ≤ S) (h : ∀ a ∈ l, (enc a).length ≤ c * (S + 1) ^ k) :
    (encList enc l).length ≤ (2 * c + 1) * (S + 1) ^ (k + 1) := by
  have := length_encList_le_mul enc (Nat.le_succ_of_le hl) h
  have : S + 1 ≤ (S + 1) ^ (k + 1) := Nat.le_self_pow (by omega) _
  rw [pow_succ'] at this ⊢
  linarith

/-- The index of a source: its bit index, `0` for a constant. -/
def Src.idx : Src → ℕ
  | .hid i => i
  | .recv i => i
  | .const _ => 0

private theorem length_eSrc_le (s : Src) : (eSrc s).length ≤ s.idx + 3 := by
  cases s <;> simp [eSrc_apply, eSrc_toSum, Src.idx]

/-- A list of at most `S` sources, each of index at most `S`. -/
def SrcsSmall (S : ℕ) (l : List Src) : Prop :=
  l.length ≤ S ∧ ∀ s ∈ l, s.idx ≤ S

/-- A small list of sources is at most `7 * (S + 1) ^ 2` long. -/
private theorem length_encList_eSrc_le {S : ℕ} {l : List Src} (h : SrcsSmall S l) :
    (encList eSrc l).length ≤ 7 * (S + 1) ^ 2 :=
  length_encList_le_pow eSrc (c := 3) (k := 1) h.1 fun s hs => by
    have := length_eSrc_le s
    have := h.2 s hs
    rw [pow_one]
    omega

/-- At most `S` small lists of sources are at most `15 * (S + 1) ^ 3` long. -/
private theorem length_encList_srcs_le {S : ℕ} {ls : List (List Src)} (hl : ls.length ≤ S)
    (h : ∀ l ∈ ls, SrcsSmall S l) : (encList (encList eSrc) ls).length ≤ 15 * (S + 1) ^ 3 :=
  length_encList_le_pow (encList eSrc) (c := 7) (k := 2) hl fun l hl =>
    length_encList_eSrc_le (h l hl)

/-- A selector map whose numbers, encoded tables and source lists are bounded by `S`. -/
structure SelectorMap.Small (S : ℕ) (d : SelectorMap) : Prop where
  copies : d.copies ≤ S
  headerBits : d.headerBits ≤ S
  selectors : d.selectors ≤ S
  anchor : d.anchor ≤ S
  widths : (encList (encList encUnary) d.widths).length ≤ S
  checks : (encList (encProd (encList encUnary) encUnary) d.checks).length ≤ S
  table : (encList (encList encUnary) d.table).length ≤ S
  supplyLength : d.supply.length ≤ S
  demandLength : d.demand.length ≤ S
  supply : ∀ l ∈ d.supply, SrcsSmall S l
  demand : ∀ l ∈ d.demand, SrcsSmall S l

/-- A small selector map is at most `81 * (S + 1) ^ 3` long. -/
private theorem length_eSelectorMap_le {S : ℕ} {d : SelectorMap} (h : d.Small S) :
    (eSelectorMap d).length ≤ 81 * (S + 1) ^ 3 := by
  have := length_encList_srcs_le h.supplyLength h.supply
  have := length_encList_srcs_le h.demandLength h.demand
  have : S + 1 ≤ (S + 1) ^ 3 := Nat.le_self_pow (by omega) _
  have := h.copies
  have := h.headerBits
  have := h.selectors
  have := h.anchor
  have := h.widths
  have := h.checks
  have := h.table
  enc_len [eSelectorMap_apply]

/-- A recipe whose hidden width, list lengths, sources and maps are bounded by `S`. -/
structure LocalRecipe.Small (S : ℕ) (R : LocalRecipe) : Prop where
  hidden : R.hidden ≤ S
  fieldsLength : R.fields.length ≤ S
  oldOutLength : R.oldOut.length ≤ S
  mapsLength : R.maps.length ≤ S
  fields : ∀ l ∈ R.fields, SrcsSmall S l
  oldOut : ∀ l ∈ R.oldOut, SrcsSmall S l
  maps : ∀ d ∈ R.maps, d.Small S

-- A one-map recipe exercises both structures and the source-index bound.
private example :
    LocalRecipe.Small 1
      ⟨1, [[.hid 0]], [⟨1, 0, 1, 0, [[.recv 0]], [], [], [[.hid 0]], []⟩], []⟩ := by
  constructor
  · decide
  · decide
  · decide
  · decide
  · simp [SrcsSmall, Src.idx]
  · simp
  · simp only [List.mem_singleton, forall_eq]
    constructor <;> simp [SrcsSmall, Src.idx]

/-- **A small recipe is at most `376 * (S + 1) ^ 4` long.** -/
theorem length_eLocalRecipe_le {S : ℕ} {R : LocalRecipe} (h : R.Small S) :
    (eLocalRecipe R).length ≤ 376 * (S + 1) ^ 4 := by
  have := length_encList_srcs_le h.fieldsLength h.fields
  have := length_encList_srcs_le h.oldOutLength h.oldOut
  have : (encList eSelectorMap R.maps).length ≤ 163 * (S + 1) ^ 4 :=
    length_encList_le_pow eSelectorMap (c := 81) (k := 3) h.mapsLength
      fun d hd => length_eSelectorMap_le (h.maps d hd)
  have : (S + 1) ^ 3 ≤ (S + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have : S + 1 ≤ (S + 1) ^ 4 := Nat.le_self_pow (by omega) _
  have := h.hidden
  enc_len [eLocalRecipe_apply, LocalRecipe.tuple]

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
