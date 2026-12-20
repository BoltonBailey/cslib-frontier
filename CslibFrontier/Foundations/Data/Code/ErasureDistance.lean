/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.Basic
public import CslibFrontier.Foundations.Data.Code.ErrorsAndErasures

/-!
# Unique decoding with errors and erasures

Two candidates can disagree only at erased positions or where one of them disagrees with the
received word. Thus erasures cost one unit of distance each, and an error budget shared by
both candidates costs two units per error. No linearity or common alphabet is required.

## Main results

* `eq_of_errors_and_erasures_lt_minDist` compares candidates with different error budgets.
* `exists_errorsAndErasuresDecoder` gives a single decoder for correction and detection
  with budgets that depend on the number of erasures.

## References

* [Roth2006], Theorem 1.7, pp. 16–17.
-/

public section

namespace Cslib.Code

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*} [∀ i, DecidableEq (β i)]

/-- With no erasures the error count is the ordinary Hamming distance. -/
@[simp] theorem card_disagreementsOutside_empty (w x : ∀ i, β i) :
    (disagreementsOutside ∅ w x).card = hammingDist w x := by
  simp [disagreementsOutside, hammingDist]

/-- Bound the distance between candidates by counting erased positions only once. -/
theorem hammingDist_le_card_erasures_add (erased : Finset ι) (w x y : ∀ i, β i) :
    hammingDist x y ≤ #erased + (#(disagreementsOutside erased w x) +
      #(disagreementsOutside erased w y)) := by
  have hsub : (univ.filter fun i => x i ≠ y i) ⊆
      erased ∪ (disagreementsOutside erased w x ∪ disagreementsOutside erased w y) := by
    intro i hi
    have hy := (mem_filter.mp hi).2
    by_cases hx : w i = x i
    · have h := mem_union_disagreementsOutside_of_ne erased (w := w) (c := y) i (hx.symm ▸ hy)
      exact union_subset_union_right subset_union_right h
    have h := mem_union_disagreementsOutside_of_ne erased i hx
    exact union_subset_union_right subset_union_left h
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))

/-- Two codewords compatible with the same unerased observations coincide if the erasure
count plus their two error budgets is strictly below the minimum distance. -/
theorem eq_of_errors_and_erasures_lt_minDist {C : Set (∀ i, β i)}
    {x y w : ∀ i, β i} {erased : Finset ι} {a b : ℕ}
    (h : ((#erased + (a + b) : ℕ) : ℕ∞) < minDist C)
    (hx : x ∈ C) (hy : y ∈ C) (ha : #(disagreementsOutside erased w x) ≤ a)
    (hb : #(disagreementsOutside erased w y) ≤ b) : x = y := by
  by_contra hne
  exact (natCast_lt_minDist_iff.mp h x hx y hy hne).not_ge
    ((hammingDist_le_card_erasures_add erased w x y).trans
      (Nat.add_le_add_left (Nat.add_le_add ha hb) _))

/-- Correction and detection with erasures, [Roth2006], Theorem 1.7, pp. 16–17.
The decoder sees `none` at erased positions. Its output is a codeword or `none` for a
detected failure. At each erasure count, it corrects up to `τ` errors and detects the
next `σ` errors whenever the distance budget permits. This pointwise guarantee applies
to any channel and to coordinate-dependent alphabets. It gives no running-time bound. -/
theorem exists_errorsAndErasuresDecoder (C : Set (∀ i, β i)) (τ σ : ℕ → ℕ) :
    ∃ D : (∀ i, Option (β i)) → Option C,
      ∀ (E : Finset ι) (w : ∀ i, β i) (x : C),
        ((2 * τ #E + σ #E + #E : ℕ) : ℕ∞) < minDist C →
        #(disagreementsOutside E w x) ≤ τ #E + σ #E →
        D (fun i => if i ∈ E then none else some (w i)) =
          if #(disagreementsOutside E w x) ≤ τ #E then some x else none := by
  classical
  let erased (y : ∀ i, Option (β i)) := univ.filter fun i => y i = none
  let fits (y : ∀ i, Option (β i)) (c : C) :=
    #(disagreementsOutside (erased y) (fun i => (y i).getD (c.val i)) c) ≤ τ #(erased y)
  refine ⟨fun y => if h : ∃ c, fits y c then some h.choose else none, ?_⟩
  intro E w x hd hx
  let y : ∀ i, Option (β i) := fun i => if i ∈ E then none else some (w i)
  have hs : erased y = E := by
    ext i
    by_cases hi : i ∈ E <;> simp [erased, y, hi]
  have test (c : C) : fits y c ↔ #(disagreementsOutside E w c) ≤ τ #E := by
    have he : disagreementsOutside E (fun i => (y i).getD (c.val i)) c =
        disagreementsOutside E w c := by
      ext i
      by_cases hi : i ∈ E <;> simp [disagreementsOutside, y, hi]
    unfold fits
    rw [hs, he]
  dsimp only
  split
  next h =>
    have hc := (test h.choose).mp h.choose_spec
    have he : h.choose = x := Subtype.ext
      (eq_of_errors_and_erasures_lt_minDist (by rwa [show #E + (τ #E + (τ #E + σ #E)) =
        2 * τ #E + σ #E + #E by omega]) h.choose.property x.property hc hx)
    rw [← he, ite_eq_left hc]
  next h => exact (ite_eq_right (fun hc => h ⟨x, (test x).mpr hc⟩)).symm

end Cslib.Code
