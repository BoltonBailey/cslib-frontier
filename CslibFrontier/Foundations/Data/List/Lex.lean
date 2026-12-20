/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/List/Lex.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.List.Lex

/-!
# Prefixes and intervals in the lexicographic order on lists

A prefix of a list is lexicographically at most that list (`Cslib.ForMathlib.List.isPrefix_le`),
and the extensions of any prefix form an order-convex interval under the lexicographic order
(`Cslib.ForMathlib.List.IsPrefix.of_le_of_le`,
`Cslib.ForMathlib.List.IsPrefix.of_prefix_of_le_of_le`). Lists of equal length keep a strict
comparison when anything is appended to them
(`Cslib.ForMathlib.List.append_lt_append_of_lt_of_length_eq`).

Mathlib's lexicographic `LinearOrder` on lists replaces core's `≤` on lists, so core's
`List.cons_le_cons_iff` does not apply to it; `Cslib.ForMathlib.List.cons_le_cons_iff'` is its
counterpart.

## Main results

* `Cslib.ForMathlib.List.cons_le_cons_iff'`: `a :: l ≤ b :: l'` iff `a < b`, or `a = b` and
  `l ≤ l'`.
* `Cslib.ForMathlib.List.append_lt_append_of_lt_of_length_eq`: if `a < b` and `a`, `b` have the
  same length, then `a ++ c < b ++ d`.
* `Cslib.ForMathlib.List.isPrefix_le`: if `a <+: b`, then `a ≤ b` lexicographically.
* `Cslib.ForMathlib.List.IsPrefix.of_le_of_le`: if `p <+: b` and `p ≤ c ≤ b`, then `p <+: c`.
* `Cslib.ForMathlib.List.IsPrefix.of_prefix_of_le_of_le`: if `p <+: a`, `p <+: b`, and
  `a ≤ c ≤ b`, then `p <+: c`.
* `Cslib.ForMathlib.List.replicate_false_le`, `Cslib.ForMathlib.List.le_replicate_true`: the
  all-`false` and all-`true` words are the least and greatest Boolean words of their length.
-/

public section

namespace Cslib.ForMathlib.List

open _root_.List

universe u
variable {α : Type u} [LinearOrder α]

/-- Comparing lists with heads: compare the heads, and the tails when the heads agree. -/
theorem cons_le_cons_iff' {a b : α} {l l' : List α} :
    a :: l ≤ b :: l' ↔ a < b ∨ a = b ∧ l ≤ l' := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, show a :: l < b :: l' ↔ Lex (· < ·) (a :: l) (b :: l')
    from Iff.rfl, cons_lex_cons_iff, cons.injEq]
  exact ⟨fun
    | .inl (.inl h) => .inl h
    | .inl (.inr ⟨rfl, h⟩) => .inr ⟨rfl, .inl h⟩
    | .inr ⟨rfl, rfl⟩ => .inr ⟨rfl, .inr rfl⟩, fun
    | .inl h => .inl (.inl h)
    | .inr ⟨rfl, .inl h⟩ => .inl (.inr ⟨rfl, h⟩)
    | .inr ⟨rfl, .inr rfl⟩ => .inr ⟨rfl, rfl⟩⟩

/-- A strict comparison between lists of the same length survives appending anything to them:
it is decided at a position inside both. -/
theorem append_lt_append_of_lt_of_length_eq {a b : List α} (h : a < b)
    (hlen : a.length = b.length) (c d : List α) : a ++ c < b ++ d := by
  change Lex (· < ·) a b at h
  induction h with
  | nil => simp at hlen
  | cons _ ih => exact Lex.cons (ih (by simpa using hlen))
  | rel h => exact Lex.rel h

/-- A list is lexicographically at most every list it is a prefix of. -/
theorem isPrefix_le {a b : List α} (h : a <+: b) : a ≤ b := by
  obtain ⟨tail, rfl⟩ := h
  induction a with
  | nil =>
    cases tail with
    | nil => exact le_rfl
    | cons _ _ => exact le_of_lt (show ([] : List α) < _ from Lex.nil)
  | cons a _ ih => exact cons_le_cons a ih

/-- A list lexicographically between a prefix `p` of `b` and `b` itself also has `p` as a prefix. -/
theorem IsPrefix.of_le_of_le {p b c : List α}
    (hb : p <+: b) (hpc : p ≤ c) (hcb : c ≤ b) : p <+: c := by
  induction p generalizing b c with
  | nil => exact nil_prefix
  | cons h p ih =>
    obtain ⟨bs, rfl⟩ := hb
    cases c with
    | nil => exact (not_lt_of_ge hpc (show ([] : List α) < h :: p from Lex.nil)).elim
    | cons k cs =>
      have head_le {a b : α} {as bs : List α} (hh : a :: as ≤ b :: bs) : a ≤ b :=
        (cons_le_cons_iff'.mp hh).elim le_of_lt (·.1.le)
      obtain rfl : h = k := le_antisymm (head_le hpc) (head_le hcb)
      have tail_le {as bs : List α} (hh : h :: as ≤ h :: bs) : as ≤ bs :=
        (cons_le_cons_iff'.mp hh).elim (fun hlt => (lt_irrefl h hlt).elim) (·.2)
      obtain ⟨ds, he⟩ := ih ⟨bs, rfl⟩ (tail_le hpc) (tail_le hcb)
      exact ⟨ds, congrArg (cons h) he⟩

/-- Lists with a common prefix form a lexicographic interval. -/
theorem IsPrefix.of_prefix_of_le_of_le {p a b c : List α}
    (ha : p <+: a) (hb : p <+: b) (hac : a ≤ c) (hcb : c ≤ b) : p <+: c :=
  IsPrefix.of_le_of_le hb ((isPrefix_le ha).trans hac) hcb

/-- The all-`false` word is lexicographically least among Boolean words of its length. -/
theorem replicate_false_le : ∀ {w : List Bool}, replicate w.length false ≤ w
  | [] => le_rfl
  | false :: _ => cons_le_cons_iff'.2 (.inr ⟨rfl, replicate_false_le⟩)
  | true :: _ => cons_le_cons_iff'.2 (.inl rfl)

/-- The all-`true` word is lexicographically greatest among Boolean words of its length. -/
theorem le_replicate_true : ∀ {w : List Bool}, w ≤ replicate w.length true
  | [] => le_rfl
  | false :: _ => cons_le_cons_iff'.2 (.inl rfl)
  | true :: _ => cons_le_cons_iff'.2 (.inr ⟨rfl, le_replicate_true⟩)

end Cslib.ForMathlib.List
