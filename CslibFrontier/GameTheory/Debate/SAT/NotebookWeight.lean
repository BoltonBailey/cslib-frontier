/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Debate.SAT.UniformSwap

/-!
# Notebook weights for a list of variables

## Main definitions

`bookWeight` multiplies the choice weights at the first appearances of variables.

## Main results

Under the boundary and size bounds, `bookWeight_empty` gives every consistent swap the same
weight. The proof of `notebook_average` uses this identity to replace the notebook weights
by a uniform average.

## References

[HeckettCostaWaldchen2026, Section 4.4, Lemma 5].
-/

public section

namespace Cslib.GameTheory.Debate.SAT.Recall

open Finset
noncomputable section

variable {κ : Type} {N r : ℕ} {G : κ → Fin N → Prop} [∀ c v, Decidable (G c v)]

/-- `bookWeight G r f S xs` multiplies one factor for each new variable in `xs`, starting with
the variables in `S` already known. For a variable `i` outside `S`, the factor is the reciprocal
of the number of bits `b` for which `f` with value `b` at `i` is consistent on `insert i S`.
A variable already in `S` contributes one. -/
@[expose] def bookWeight (G : κ → Fin N → Prop) [∀ c v, Decidable (G c v)]
    (r : ℕ) (f : Fin N → Bool) : Finset (Fin N) → List (Fin N) → ℝ
  | _, [] => 1
  | S, i :: is =>
    (if i ∈ S then 1 else
      (Nat.card {b : Bool // ConsistentSwap G r (Function.update f i b) (insert i S)} : ℝ)⁻¹) *
      bookWeight G r f (insert i S) is

private theorem extend_consistent {S : Finset (Fin N)} {f : Fin N → Bool}
    (hf : ConsistentSwap G r f S) :
    (fun i : ↥S => f i) ∈ swapGroup G r S := by
  apply hf.congr
  intro i hi
  simp [extendBits, hi]

private theorem book_count
    (h2 : ∀ C : Finset κ, r < #C → #C ≤ 2 * r →
      N ≤ 100 * #(parityBoundary (fun c => {i | G c i}) C))
    {S : Finset (Fin N)} {i : Fin N} (hi : i ∉ S) (hs : 100 * #(insert i S) ≤ N)
    {f : Fin N → Bool} (hf : ConsistentSwap G r f S) :
    Fintype.card (swapGroup G r (insert i S)) = Fintype.card (swapGroup G r S) *
      Nat.card {b : Bool // ConsistentSwap G r (Function.update f i b) (insert i S)} := by
  classical
  let p := restrictSwap (G := G) (r := r) (subset_insert i S)
  let g : swapGroup G r S := ⟨_, extend_consistent hf⟩
  let B := {b : Bool // ConsistentSwap G r (Function.update f i b) (insert i S)}
  let j : ↥(insert i S) := ⟨i, mem_insert_self _ _⟩
  have he (a : {z // p z = g}) (x : Fin N) (hx : x ∈ insert i S) :
      a.val.val ⟨x, hx⟩ = Function.update f i (a.val.val j) x := by
    by_cases h : x = i
    · subst x
      simp [j]
    rw [Function.update_of_ne h]
    exact congrArg (fun z : swapGroup G r S => z.val ⟨x, (mem_insert.mp hx).resolve_left h⟩)
      a.property
  let e : {z // p z = g} ≃ B := {
    toFun := fun a => ⟨a.val.val j, by
      apply ConsistentSwap.congr a.val.property
      intro x hx
      simpa [extendBits, hx] using he a x hx⟩
    invFun := fun b => ⟨⟨_, extend_consistent b.property⟩, by
      apply Subtype.ext
      funext x
      exact Function.update_of_ne (show x.val ≠ i from fun h => hi (h ▸ x.property)) _ _⟩
    left_inv := by
      intro a
      apply Subtype.ext
      apply Subtype.ext
      funext x
      exact (he a x x.property).symm
    right_inv := by
      intro b
      apply Subtype.ext
      exact Function.update_self i _ _ }
  obtain ⟨k, _, hk⟩ := restrictSwap_fibres h2 hs (subset_insert i S)
  have heq : Nat.card B = k := by
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
    exact hk g
  change Fintype.card _ = _ * Nat.card B
  rw [heq, ← Fintype.card_congr (Equiv.sigmaFiberEquiv p), Fintype.card_sigma]
  simp [show ∀ t, Fintype.card {z // p z = t} = k from hk]

private theorem bookWeight_ratio
    (h2 : ∀ C : Finset κ, r < #C → #C ≤ 2 * r →
      N ≤ 100 * #(parityBoundary (fun c => {i | G c i}) C))
    (xs : List (Fin N)) (S : Finset (Fin N)) (hs : 100 * #(S ∪ xs.toFinset) ≤ N)
    (f : Fin N → Bool) (hf : ConsistentSwap G r f (S ∪ xs.toFinset)) :
    bookWeight G r f S xs = (Fintype.card (swapGroup G r S) : ℝ) /
      (Fintype.card (swapGroup G r (S ∪ xs.toFinset)) : ℝ) := by
  induction xs generalizing S with
  | nil =>
    have hcard : 0 < (Fintype.card (swapGroup G r S) : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [bookWeight, List.toFinset_nil, union_empty, div_self hcard.ne']
  | cons i xs ih =>
    have he : S ∪ (i :: xs).toFinset = insert i S ∪ xs.toFinset := by
      ext j
      simp
    rw [he] at hs hf ⊢
    rw [bookWeight, ih _ hs hf]
    by_cases hi : i ∈ S
    · rw [insert_eq_of_mem hi, ite_eq_left hi, one_mul]
    rw [ite_eq_right hi]
    have hsub : insert i S ⊆ insert i S ∪ xs.toFinset := subset_union_left
    have hsize := (Nat.mul_le_mul_left 100 (card_le_card hsub)).trans hs
    have hf' : ConsistentSwap G r f S :=
      fun C hn hC => hf C hn (hC.trans ((subset_insert i S).trans hsub))
    have hcard := book_count h2 hi hsize hf'
    have hpos := Fintype.card_pos (α := swapGroup G r (insert i S))
    rw [hcard] at hpos ⊢
    have hb := (Nat.mul_pos_iff_of_pos_left Fintype.card_pos).mp hpos
    rw [Nat.cast_mul]
    field_simp

/-- Under the boundary and size bounds, starting from the empty set gives each consistent `f`
weight one divided by the number of consistent swaps on the variables in `xs`. -/
theorem bookWeight_empty
    (h2 : ∀ C : Finset κ, r < #C → #C ≤ 2 * r →
      N ≤ 100 * #(parityBoundary (fun c => {i | G c i}) C))
    (xs : List (Fin N)) (hs : 100 * #xs.toFinset ≤ N)
    (f : Fin N → Bool) (hf : ConsistentSwap G r f xs.toFinset) :
    bookWeight G r f ∅ xs = (Fintype.card (swapGroup G r xs.toFinset) : ℝ)⁻¹ := by
  have he : Fintype.card (swapGroup G r ∅) = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨0, fun y => ?_⟩
    apply Subtype.ext
    funext i
    exact False.elim (notMem_empty _ i.property)
  have h := bookWeight_ratio h2 xs ∅ (by simpa using hs) f (by simpa using hf)
  rw [empty_union, he, Nat.cast_one, one_div] at h
  exact h

end

end Cslib.GameTheory.Debate.SAT.Recall
