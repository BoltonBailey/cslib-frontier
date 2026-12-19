/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Forest

/-!
# Choice-word trees and tracers for forest banks

Constructs the canonical choice-word forest over `Cslib.Polyhedra.Hirsch.Forest.Word Choice height`
(lists of length at most `height` over `Choice`, with each word's parent given by its tail) and uses
a disjoint union of `limit + 1` copies to prove `Cslib.Polyhedra.Hirsch.Forest.tracer`: every
`Forest.bank Choice height` admits a `Bank.Tracer` at any `limit` of size at most
`(limit + 1) * (Fintype.card Choice + 1) ^ height` and ancestor span `height + 1`.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Forest.Word`: lists over `Choice` of length at most `height`.
* `Cslib.Polyhedra.Hirsch.Forest.Word.code`: fixed-length encoding of `Word Choice height` into
  `Fin height → Option Choice`.
* `Cslib.Polyhedra.Hirsch.Forest.Word.route`: ancestor path of a word obtained by repeatedly
  peeling off its head choice.

## Main results

* `Cslib.Polyhedra.Hirsch.Forest.Word.injective`: `Word.code` is injective (giving finiteness and
  the `(Fintype.card Choice + 1) ^ height` cardinality bound).
* `Cslib.Polyhedra.Hirsch.Forest.tracer`: `Forest.bank Choice height` admits a `Bank.Tracer` at
  every `limit` with size `(limit + 1) * (Fintype.card Choice + 1) ^ height` and span `height + 1`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Word` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch.Forest

/-- Lists over `Choice` of length at most `height`. -/
abbrev Word (Choice : Type*) (height : ℕ) := {word : List Choice // word.length ≤ height}

namespace Word

variable {Choice : Type*} {height : ℕ}

/-- Encodes a `Word Choice height` as the function `idx ↦ word[idx]? : Fin height → Option Choice`.
-/
def code (word : Word Choice height) (idx : Fin height) := word.val[idx.val]?

/-- The fixed-length encoding `Word.code` is injective. -/
theorem injective : Function.Injective (code (Choice := Choice) (height := height)) := by
  intro first last he
  apply Subtype.ext
  apply List.ext_getElem?
  intro idx
  by_cases hi : idx < height
  · exact congrFun he ⟨idx, hi⟩
  · rw [List.getElem?_eq_none (first.property.trans (le_of_not_gt hi)),
      List.getElem?_eq_none (last.property.trans (le_of_not_gt hi))]

instance [Finite Choice] : Finite (Word Choice height) := Finite.of_injective code injective
instance [Finite Choice] : Fintype (Word Choice height) := Fintype.ofFinite _

/-- There are at most `(Fintype.card Choice + 1) ^ height` words of length at most `height`. -/
private theorem size [Fintype Choice] : Fintype.card (Word Choice height) ≤
    (Fintype.card Choice + 1) ^ height := by
  simpa using Fintype.card_le_of_injective (code (Choice := Choice) (height := height)) injective

/-- Ancestor path of `word` in the choice-word tree, stepping from `opt :: rest` to `(rest, opt)`.
-/
def route : (word : List Choice) → word.length ≤ height → List (Word Choice height × Choice)
  | [], _ => []
  | opt :: rest, hh =>
    (⟨rest, by simpa using Nat.le_of_succ_le hh⟩, opt) ::
      route rest (by simpa using Nat.le_of_succ_le hh)

@[simp] theorem route_length (word : List Choice) (hh : word.length ≤ height) :
    (route word hh).length = word.length := by
  induction word <;> simp [route, *]

/-- Full choice-word `Forest` on `Word Choice height` with parent paths given by `Word.route`. -/
private def tree (Choice : Type*) (height : ℕ) : Forest (Word Choice height) Choice height where
  path word := route word.val word.property
  proper := by
    rintro ⟨_ | ⟨opt, rest⟩, hh⟩ parent label tail he
    · simp [route] at he
    · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := List.cons.inj he
      rfl
  bounded word := by simpa using word.property

/-- Every viable subset of the full choice-word tree is nonempty (following a winning strategy from
`[]` reaches a full-height word in `usable`). -/
private theorem nonempty_of_viable {usable : Set (Word Choice height)}
    (hv : (tree Choice height).Viable usable) : usable.Nonempty := by
  obtain ⟨pick, hp⟩ := hv
  by_contra hn
  have hex : ∀ len ≤ height, ∃ word : Word Choice height,
      Live usable pick ((tree Choice height).path word) ∧ word.val.length = len := by
    intro len
    induction len with
    | zero => exact fun _ => ⟨⟨[], by simp⟩, live_nil usable pick, rfl⟩
    | succ len ih =>
      intro hh
      obtain ⟨word, hw, he⟩ := ih (by omega)
      refine ⟨⟨pick word :: word.val, by simpa [he]⟩, ?_, by simp [he]⟩
      exact (live_cons ..).mpr ⟨fun hi => hn ⟨word, hi⟩, rfl, hw⟩
  obtain ⟨word, hw, he⟩ := hex height le_rfl
  exact hn ⟨word, hp word hw (by simpa [tree] using he)⟩

end Word

/-- Joining `limit + 1` copies of the choice-word tree yields a `Bank.Tracer` for
`Forest.bank Choice height` of size at most `(limit + 1) * (Fintype.card Choice + 1) ^ height` and
ancestor span `height + 1`. -/
-- mono-type: Tracer bundles Program.Coord in Type
theorem tracer (Choice : Type) [Fintype Choice] [Nonempty Choice] (height limit : ℕ) :
    (bank Choice height).Tracer limit ((limit + 1) * (Fintype.card Choice + 1) ^ height)
      (height + 1) := by
  let seq := fun _ : Fin (limit + 1) => Word.tree Choice height
  let tree := join seq
  refine ⟨tree.program, tree.accepts, ?_, ?_, tree.ancestors_bound⟩
  · intro usable hv
    have hh := (join_viable seq usable).mp hv
    choose coord hc using fun idx => Word.nonempty_of_viable (hh idx)
    let fn := fun idx => (⟨idx, coord idx⟩ : tree.program.Coord)
    have hi : Function.Injective fn := fun _ _ he => congrArg Sigma.fst he
    have hle := ncard_le_ncard_of_injOn fn (s := univ) (t := usable) (fun idx _ => hc idx) hi.injOn
    simpa using hle
  · change Fintype.card (Σ _ : Fin (limit + 1), Word Choice height) ≤ _
    simpa using Nat.mul_le_mul_left (limit + 1) (Word.size (Choice := Choice) (height := height))

end Cslib.Polyhedra.Hirsch.Forest
