/-
Copyright (c) 2026 Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ErrorsAndErasures
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Fintype.Card

/-!
# Errors and erasures under changes of coordinates

Zero-extension restores the symbols fixed by shortening. The remaining disagreements
move along the embedding. Puncturing is different, since each omitted symbol is unknown.
Marking these symbols as erasures leaves exactly the errors between the restricted words.

## Main definitions

* `Cslib.Code.extend` restores omitted coordinates with zeros.

## Main results

* `Cslib.Code.disagreementsOutside_extend` transports the unerased error positions.
* `Cslib.Code.card_erasures_puncture` counts punctures and transmitted erasures together.
* `Cslib.Code.disagreementsOutside_puncture` identifies the surviving error positions.

These original results apply to both the distance of a shortened code and the recovery
of a word after shortening, puncturing and transmission errors.
-/

public section

namespace Cslib.Code

/-- Extending a word `z : κ → M` by zero outside the image of an embedding `emb : κ ↪ ι`. -/
noncomputable def extend {κ ι M : Type*} [Zero M]
    (emb : κ ↪ ι) (z : κ → M) : ι → M :=
  Function.extend emb z 0

/-- Express zero-extension in terms of the underlying function extension. -/
theorem extend_eq {κ ι M : Type*} [Zero M] (emb : κ ↪ ι) (z : κ → M) :
    extend emb z = Function.extend emb z 0 := by rfl

/-- Extension agrees with `z` on the retained coordinates. -/
@[simp]
theorem extend_emb {κ ι M : Type*} [Zero M]
    (emb : κ ↪ ι) (z : κ → M) (j : κ) : extend emb z (emb j) = z j :=
  emb.injective.extend_apply z 0 j

/-- Extension vanishes outside the image of `emb`. -/
theorem extend_of_notMem {κ ι M : Type*} [Zero M]
    (emb : κ ↪ ι) (z : κ → M) {i : ι} (hi : ∀ j, emb j ≠ i) : extend emb z i = 0 :=
  by simpa only [extend, Pi.zero_apply] using
    Function.extend_apply' (f := emb) z 0 i (not_exists.2 hi)

/-- Zero-extension along an embedding is injective. -/
theorem extend_injective {κ ι M : Type*} [Zero M]
    (emb : κ ↪ ι) : Function.Injective (extend (M := M) emb) :=
  Function.extend_injective emb.injective (0 : ι → M)

open Finset

/-- Extending both words by zero just transports the unerased disagreements along
the embedding. In particular, the padded positions create no errors. -/
theorem disagreementsOutside_extend {κ ι M : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] [Zero M] [DecidableEq M]
    (emb : κ ↪ ι) (E : Finset κ) (w x : κ → M) :
    disagreementsOutside (E.map emb) (extend emb w) (extend emb x) =
      (disagreementsOutside E w x).map emb := by
  ext i
  by_cases h : ∃ j, emb j = i
  · obtain ⟨j, rfl⟩ := h
    simp [disagreementsOutside, mem_map']
  simp [disagreementsOutside, extend_of_notMem emb _ (not_exists.mp h), mem_map,
    not_exists.mp h]

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- Punctures and erasures within the retained coordinates are disjoint. -/
theorem card_erasures_puncture (kept : κ ↪ ι) (E : Finset κ) :
    ((univ.map kept)ᶜ ∪ E.map kept).card =
      Fintype.card ι - Fintype.card κ + E.card := by
  have hd : Disjoint (univ.map kept)ᶜ (E.map kept) :=
    disjoint_compl_left.mono_right (map_subset_map.mpr (subset_univ E))
  rw [card_union_of_disjoint hd, card_compl, card_map, card_map, card_univ]

/-- Treating all punctures as erasures leaves precisely the observed disagreements
between the restricted words. Symbols at the punctured positions are arbitrary. -/
theorem disagreementsOutside_puncture [DecidableEq κ] {β : ι → Type*}
    [∀ i, DecidableEq (β i)] (kept : κ ↪ ι) (E : Finset κ) (w c : ∀ i, β i) :
    disagreementsOutside ((univ.map kept)ᶜ ∪ E.map kept) w c =
      (disagreementsOutside E (fun i => w (kept i)) (fun i => c (kept i))).map kept := by
  ext i
  by_cases h : ∃ j, kept j = i
  · obtain ⟨j, rfl⟩ := h
    simp [disagreementsOutside, mem_map']
  simp [disagreementsOutside, mem_map, not_exists.mp h]

end Cslib.Code
