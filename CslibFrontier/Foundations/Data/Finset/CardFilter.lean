/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/Finset/Card.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.BooleanAlgebra

/-!
# Complement, additive, and disjoint-union cardinality bounds for filtered finsets

Elementary cardinality identities and inequalities for `Finset.filter` derived directly from
pointwise Boolean hypotheses on `s`, avoiding manual `Finset.card_filter_add_card_filter_not`
arithmetic, `Finset.filter_or`, `Finset.disjoint_filter`, and unnecessary `[DecidableEq α]`
arguments.

## Main results

* `Finset.card_filter_not`: `#{x ∈ s | ¬p x} = #s - #{x ∈ s | p x}`.
* `Finset.card_filter_eq_sub`: `#{x ∈ s | p x} = #s - #{x ∈ s | ¬p x}`.
* `Finset.card_filter_le_add`: if `r x → p x ∨ q x` on `s`, then
  `#{x ∈ s | r x} ≤ #{x ∈ s | p x} + #{x ∈ s | q x}`.
* `Finset.card_filter_eq_add`: if `r x ↔ p x ∨ q x` and `p`, `q` are disjoint on `s`, then
  `#{x ∈ s | r x} = #{x ∈ s | p x} + #{x ∈ s | q x}`.
* `Cslib.ForMathlib.Finset.card_filter_insert_of_off`: flipping one element `a ∈ s` from `¬p a` to
  `q a` while preserving the predicate elsewhere on `s` gives
  `(s.filter q).card = (s.filter p).card + 1`.
-/

public section

namespace Finset

variable {α : Type*}

/-- The number of elements of `s` failing `p` is `#s - #{x ∈ s | p x}`. -/
theorem card_filter_not (s : Finset α) (p : α → Prop) [DecidablePred p] :
    #{x ∈ s | ¬p x} = #s - #(s.filter p) :=
  Nat.eq_sub_of_add_eq' (card_filter_add_card_filter_not p)

/-- The number of elements of `s` satisfying `p` is `#s - #{x ∈ s | ¬p x}`. -/
theorem card_filter_eq_sub (s : Finset α) (p : α → Prop) [DecidablePred p] :
    #(s.filter p) = #s - #{x ∈ s | ¬p x} :=
  Nat.eq_sub_of_add_eq (card_filter_add_card_filter_not p)

/-- Binary union bound for filtered finsets: if `r x → p x ∨ q x` for every `x ∈ s`, then
`#{x ∈ s | r x} ≤ #{x ∈ s | p x} + #{x ∈ s | q x}`. -/
theorem card_filter_le_add (s : Finset α) {r p q : α → Prop}
    [DecidablePred r] [DecidablePred p] [DecidablePred q]
    (h : ∀ x ∈ s, r x → p x ∨ q x) :
    #(s.filter r) ≤ #(s.filter p) + #(s.filter q) := by
  classical
  exact (card_le_card (t := {x ∈ s | p x ∨ q x}) fun x hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1, h x (mem_filter.mp hx).1 (mem_filter.mp hx).2⟩).trans
    ((filter_or p q s).symm ▸ card_union_le _ _)

/-- Disjoint binary partition for filtered finsets: if `r x ↔ p x ∨ q x` and `p`, `q` are disjoint
on `s`, then `#{x ∈ s | r x} = #{x ∈ s | p x} + #{x ∈ s | q x}`. -/
theorem card_filter_eq_add (s : Finset α) {r p q : α → Prop}
    [DecidablePred r] [DecidablePred p] [DecidablePred q]
    (hr : ∀ x ∈ s, r x ↔ p x ∨ q x) (hdisj : ∀ x ∈ s, p x → ¬q x) :
    #(s.filter r) = #(s.filter p) + #(s.filter q) := by
  classical
  rw [filter_congr hr, filter_or, card_union_of_disjoint (disjoint_filter.mpr hdisj)]

end Finset

namespace Cslib.ForMathlib.Finset

variable {α : Type*}

/-- Flipping a single element `a ∈ s` from `¬ p a` to `q a` while preserving the filter
predicate at all other elements of `s` increases `(s.filter _).card` by `1`. -/
theorem card_filter_insert_of_off (s : Finset α) {p q : α → Prop}
    [DecidablePred p] [DecidablePred q] {a : α} (ha : a ∈ s)
    (hpa : ¬ p a) (hqa : q a) (hother : ∀ i ∈ s, i ≠ a → (q i ↔ p i)) :
    (s.filter q).card = (s.filter p).card + 1 := by
  classical
  have hset : s.filter q = insert a (s.filter p) := _root_.Finset.ext fun i => by
    simp only [_root_.Finset.mem_filter, _root_.Finset.mem_insert]
    by_cases hi : i = a
    · subst hi
      exact ⟨fun _ => Or.inl rfl, fun _ => ⟨ha, hqa⟩⟩
    · exact ⟨fun ⟨his, hqi⟩ => Or.inr ⟨his, (hother i his hi).mp hqi⟩,
        fun h => h.elim (fun h' => absurd h' hi) fun ⟨his, hpi⟩ =>
          ⟨his, (hother i his hi).mpr hpi⟩⟩
  rw [hset, _root_.Finset.card_insert_of_notMem fun h => hpa (_root_.Finset.mem_filter.mp h).2]

end Cslib.ForMathlib.Finset
