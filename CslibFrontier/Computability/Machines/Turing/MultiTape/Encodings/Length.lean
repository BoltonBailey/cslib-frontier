/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (after crei/tidy-universal lands)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Lengths of encoded lists

The framed encoding of a list (`Turing.MultiTapeTM.encList`) spends `2 * |enc a| + 1` symbols on
each element `a`. In particular the sum of the lengths of its encoded elements is no longer than
the encoding, as is the list itself (`Turing.MultiTapeTM.length_le_length_encList`). Such bounds
are what a reduction needs to bound the size of its output, or a verifier the length of a
certificate, in terms of the input.

## Main results

* `Turing.MultiTapeTM.length_encList`: the exact length as one sum over the elements.
* `Turing.MultiTapeTM.length_encList_of_forall`: the length when every element has an encoding of
  the same length.
* `Turing.MultiTapeTM.getElem?_encList_of_forall`: in that case, which symbol of which element is at
  a given position.
* `Turing.MultiTapeTM.sum_length_le_length_encList`: the encoded elements are no longer, in total,
  than the encoded list.
* `Turing.MultiTapeTM.length_encList_set_le`: bound on the encoded length after replacing a list
  element.
* `Turing.MultiTapeTM.length_undelimit_add_dropDelimited_le`: the unframed prefix and remaining
  suffix of any bit list satisfy `2 * (undelimit v).length + (dropDelimited v).length ≤ v.length`.
-/

public section

namespace Turing.MultiTapeTM

variable {α : Type*} (enc : α ↪ List Bool)

/-- The length of an encoded list as one sum over its elements, the form that bounds on each
element apply to. `Cslib.Encoding.length_encList` is the normal form used by `simp`. -/
theorem length_encList (l : List α) :
    (encList enc l).length = (l.map fun a => 2 * (enc a).length + 1).sum := by
  simp [List.sum_map_add, List.sum_map_mul_left]

/-- The length of a list encoding whose elements all have encodings of length `k`: the formula
`length_encList` with equal summands. -/
theorem length_encList_of_forall (l : List α) {k : ℕ} (h : ∀ a ∈ l, (enc a).length = k) :
    (encList enc l).length = l.length * (2 * k + 1) := by
  rw [length_encList, List.map_congr_left fun a ha => by rw [h a ha], List.map_const',
    List.sum_replicate, smul_eq_mul]

/-- Reading a list encoding whose elements all have encodings of length `k`: the symbol at position
`p` is symbol `p % (2 * k + 1)` of the framed encoding of element `p / (2 * k + 1)`. -/
theorem getElem?_encList_of_forall (l : List α) {k : ℕ} (h : ∀ a ∈ l, (enc a).length = k)
    (p : ℕ) : (encList enc l)[p]? =
      l[p / (2 * k + 1)]?.bind fun a => (delimit (enc a))[p % (2 * k + 1)]? := by
  have hframed : ∀ a ∈ l, (delimit (enc a)).length = 2 * k + 1 := fun a ha => by
    rw [length_delimit, h a ha]
  by_cases hp : p / (2 * k + 1) < l.length
  · rw [List.getElem?_eq_getElem hp, Option.bind_some]
    conv_lhs => rw [← Nat.div_add_mod' p (2 * k + 1)]
    exact List.getElem?_flatMap_mul_add l (delimit ∘ enc) _ hframed hp
      (Nat.mod_lt _ (Nat.succ_pos _))
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hp), Option.bind_none]
    refine List.getElem?_eq_none ?_
    rw [length_encList_of_forall enc _ h]
    exact (Nat.mul_le_mul_right _ (Nat.le_of_not_lt hp)).trans (Nat.div_mul_le_self p _)

/-- Reversing a list preserves the full encoded size, including each element's framing. -/
@[simp, nolint simpNF] theorem length_encList_reverse (l : List α) :
    (encList enc l.reverse).length = (encList enc l).length := by
  simp

/-- The encoded elements of a list are no longer, in total, than the encoded list. -/
theorem sum_length_le_length_encList (l : List α) :
    (l.map fun a => (enc a).length).sum ≤ (encList enc l).length := by
  simp; omega

/-- Replacing an element of a list increases the encoded list length by at most
`2 * (enc x).length + 1`. -/
theorem length_encList_set_le (l : List α) (i : ℕ) (x : α) :
    (encList enc (l.set i x)).length ≤ (encList enc l).length + 2 * (enc x).length + 1 := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih => cases i <;> grind [Cslib.Encoding.length_encList]

/-- The unframed prefix and remaining suffix of any bit list satisfy
`2 * (undelimit v).length + (dropDelimited v).length ≤ v.length`. -/
theorem length_undelimit_add_dropDelimited_le :
    ∀ v : List Bool, 2 * (undelimit v).length + (dropDelimited v).length ≤ v.length
  | [] | [true] => by simp
  | false :: v => by simp
  | true :: b :: v => by
    have ih := length_undelimit_add_dropDelimited_le v
    simp; omega

end Turing.MultiTapeTM
