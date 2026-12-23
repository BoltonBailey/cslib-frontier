/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Logic.Function.Defs
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Concatenations of blocks of one length

A substitution that replaces every letter by a block of the same positive length is injective on
words as soon as it is injective on letters
(`Cslib.ForMathlib.List.flatMap_injective_of_forall_length_eq`): the blocks can be read back one
after the other. It is the case of blocks of one length of
`Cslib.ForMathlib.List.flatMap_inj_of_length_eq` for self-delimiting codes, since the length of
the concatenation gives the number of blocks. `List.flatMap_singleton_injective` is the case of
blocks of length one, and `List.length_flatMap_of_forall_length_eq` gives the length of such a
concatenation. Two substitutions whose blocks have the same lengths on the letters of a word give
the same concatenation exactly when they agree on these letters
(`Cslib.ForMathlib.List.flatMap_eq_flatMap_iff_of_forall_length_eq`).

A code `c : α → List β` is *self-delimiting* when a code word followed by anything determines the
word and what follows it: `c a ++ r = c a' ++ r'` implies `a = a'` and `r = r'`. Code words that
end in a letter that occurs nowhere else, and code words of one length for an injective code, are
of this kind. A concatenation of a known number of such code words can be read back one word
after the other (`Cslib.ForMathlib.List.flatMap_inj_of_length_eq`). The number has to be known
because a code word may be empty.

## Main results

* `Cslib.ForMathlib.List.flatMap_inj_of_length_eq`: two words of the same length with the same
  concatenation of self-delimiting code words are equal.
* `Cslib.ForMathlib.List.flatMap_append_inj_of_length_eq`: the same cancellation also identifies
  a trailing suffix.
* `Cslib.ForMathlib.List.getElem?_flatMap_of_forall_length_eq`: entry `i` of a concatenation of
  blocks of length `m` is entry `i % m` of block `i / m`.
-/

public section

namespace Cslib.ForMathlib.List

/-- With the same number of self-delimiting code words, equal concatenations determine both the
original words and any trailing suffix. -/
theorem flatMap_append_inj_of_length_eq {α β : Type*} {c : α → List β}
    (hc : ∀ a a' r r', c a ++ r = c a' ++ r' → a = a' ∧ r = r') {l l' : List α} {r r' : List β}
    (hlen : l.length = l'.length) (h : l.flatMap c ++ r = l'.flatMap c ++ r') :
    l = l' ∧ r = r' := by
  induction l generalizing l' with
  | nil =>
    have := List.length_eq_zero_iff.1 hlen.symm
    subst l'
    exact ⟨rfl, h⟩
  | cons a l ih =>
    obtain _ | ⟨a', l'⟩ := l'
    · simp at hlen
    · simp only [List.flatMap_cons, List.append_assoc] at h
      obtain ⟨rfl, htail⟩ := hc a a' _ _ h
      obtain ⟨rfl, rfl⟩ := ih (by simpa using hlen) htail
      exact ⟨rfl, rfl⟩

/-- Two words of the same length are equal if the concatenations of the code words of their
letters are equal, for a code in which a code word followed by anything determines the letter and
what follows. -/
theorem flatMap_inj_of_length_eq {α β : Type*} {c : α → List β}
    (hc : ∀ a a' r r', c a ++ r = c a' ++ r' → a = a' ∧ r = r') {l l' : List α}
    (hlen : l.length = l'.length) (h : l.flatMap c = l'.flatMap c) : l = l' :=
  (flatMap_append_inj_of_length_eq hc (r := []) (r' := []) hlen (by simpa using h)).1

/-- A substitution by blocks of one positive length is injective on words when it is injective on
letters. -/
theorem flatMap_injective_of_forall_length_eq {α β : Type*} {f : α → List β} {k : ℕ}
    (hk : 0 < k) (hlen : ∀ a, (f a).length = k) (hf : Function.Injective f) :
    Function.Injective fun w : List α => w.flatMap f := by
  intro w w' h
  refine flatMap_inj_of_length_eq (fun a a' r r' e => ?_) ?_ h
  · obtain ⟨h1, h2⟩ := List.append_inj e ((hlen a).trans (hlen a').symm)
    exact ⟨hf h1, h2⟩
  · have hl := congrArg List.length h
    rw [List.length_flatMap_of_forall_length_eq fun a _ => hlen a,
      List.length_flatMap_of_forall_length_eq fun a _ => hlen a] at hl
    exact Nat.eq_of_mul_eq_mul_right hk hl

/-- Two substitutions whose blocks have the same lengths on the letters of a word give the same
word exactly when they agree on its letters. -/
theorem flatMap_eq_flatMap_iff_of_forall_length_eq {α β : Type*} {l : List α}
    {f g : α → List β} (h : ∀ a ∈ l, (f a).length = (g a).length) :
    l.flatMap f = l.flatMap g ↔ ∀ a ∈ l, f a = g a := by
  refine ⟨fun e => ?_, List.flatMap_congr⟩
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons] at e
    obtain ⟨e1, e2⟩ := List.append_inj e (h a List.mem_cons_self)
    exact List.forall_mem_cons.2 ⟨e1, ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) e2⟩

/-- In a concatenation of blocks of length `m`, entry `i` is entry `i % m` of block `i / m`, and
there is no entry past the last block. -/
theorem getElem?_flatMap_of_forall_length_eq {α β : Type*} (xs : List α) (f : α → List β)
    {m : ℕ} (hf : ∀ x ∈ xs, (f x).length = m) (i : ℕ) :
    (xs.flatMap f)[i]? = if h : i / m < xs.length then (f xs[i / m])[i % m]? else none := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hnil : ∀ x ∈ xs, f x = [] := fun x hx => List.eq_nil_of_length_eq_zero (hf x hx)
    rw [List.flatMap_eq_nil_iff.mpr hnil]
    split
    · rw [hnil _ (List.getElem_mem _)]
      rfl
    · rfl
  split
  next hi =>
    simpa only [Nat.div_add_mod'] using
      List.getElem?_flatMap_mul_add xs f m hf hi (Nat.mod_lt i hm)
  next hi =>
    apply List.getElem?_eq_none
    rw [List.length_flatMap_of_forall_length_eq hf]
    exact (Nat.le_div_iff_mul_le hm).mp (le_of_not_gt hi)

end Cslib.ForMathlib.List
