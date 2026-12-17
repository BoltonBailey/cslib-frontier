/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, finite iteration bounds for `Mathlib/Order/FixedPoints.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.Set.BooleanAlgebra
public import Mathlib.Order.FixedPoints
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Order.Iterate

/-!
# Least fixed points on finite powersets

A monotone map on subsets of a finite type reaches its least fixed point by iterating from the
empty set at most the cardinality of the underlying type times. This is the number of elements,
not the cardinality of the powerset. No inflationarity assumption is needed: the iteration from
the empty set is increasing by monotonicity.

Similarly, an extensive map on `Finset α` whose `(n + 1)`-th iterate has cardinality at most `n`
(in particular, preserving subsets of a finite universe `U` of size `n = U.card`) reaches a fixed
point within `n` iterations, without requiring `Fintype α`.

## Main results

* `OrderHom.iterate_bot_le_lfp`: every iterate from the bottom lies below the least fixed point.
* `OrderHom.iterate_card_bot_eq_lfp`: on `Set α`, the iterate at `Fintype.card α` is the least
  fixed point, including when `α` is empty.
* `OrderHom.iterate_bot_eq_lfp_of_card_le`: every subsequent iterate has the same value.
* `Finset.iterate_fixed_of_card_le`: an extensive map on `Finset α` whose `(n + 1)`-th iterate has
  cardinality at most `n` reaches a fixed point after `n` iterations.
* `Finset.iterate_fixed_of_subset`: an extensive map on `Finset α` preserving subsets of `U`
  reaches a fixed point after `U.card` iterations from any `s₀ ⊆ U`.
-/

public section

namespace OrderHom

variable {α β : Type*}

/-- Every finite iterate from the bottom lies below the least fixed point. -/
theorem iterate_bot_le_lfp [CompleteLattice β] (f : β →o β) (n : ℕ) :
    (f^[n]) ⊥ ≤ f.lfp :=
  (f.monotone.iterate n bot_le).trans_eq (Function.iterate_fixed f.map_lfp n)

/-- A monotone map on a finite powerset reaches its least fixed point from the empty set after
at most the cardinality of the underlying type many iterations. -/
theorem iterate_card_bot_eq_lfp [Fintype α] (f : Set α →o Set α) :
    (f^[Fintype.card α]) ⊥ = f.lfp := by
  have hmono : Monotone fun n => (f^[n]) ⊥ := f.monotone.monotone_iterate_of_le_map bot_le
  have hgrowth (n : ℕ) : (f^[n]) ⊥ = f.lfp ∨ n ≤ ((f^[n]) ⊥).ncard := by
    induction n with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ n ih =>
      rcases ih with hfixed | hcard
      · exact Or.inl (by rw [Function.iterate_succ_apply', hfixed, f.map_lfp])
      · by_cases heq : (f^[n]) ⊥ = (f^[n + 1]) ⊥
        · exact Or.inl (heq ▸ le_antisymm (f.iterate_bot_le_lfp n)
            (f.lfp_le_fixed ((Function.iterate_succ_apply' f n ⊥).symm.trans heq.symm)))
        · have : ((f^[n]) ⊥).ncard < ((f^[n + 1]) ⊥).ncard :=
            Set.ncard_lt_ncard (lt_of_le_of_ne (hmono (Nat.le_succ n)) heq)
          exact Or.inr (by omega)
  rcases hgrowth (Fintype.card α) with hfixed | hcard
  · exact hfixed
  · refine le_antisymm (f.iterate_bot_le_lfp _) ?_
    rw [(Set.eq_univ_iff_ncard ((f^[Fintype.card α]) ⊥)).2 <| le_antisymm
      (Set.ncard_le_card ((f^[Fintype.card α]) ⊥))
      (by simpa only [Nat.card_eq_fintype_card] using hcard)]
    exact Set.subset_univ _

/-- Every iteration at or beyond the finite powerset bound equals the least fixed point. -/
theorem iterate_bot_eq_lfp_of_card_le [Fintype α] (f : Set α →o Set α) {n : ℕ}
    (hn : Fintype.card α ≤ n) : (f^[n]) ⊥ = f.lfp := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm, Function.iterate_add_apply, f.iterate_card_bot_eq_lfp]
  exact Function.iterate_fixed f.map_lfp k

end OrderHom

namespace Finset

variable {α : Type*}

/-- An extensive map on `Finset α` whose `(n + 1)`-th iterate has cardinality at most `n` reaches
a fixed point after `n` iterations. -/
theorem iterate_fixed_of_card_le {f : Finset α → Finset α} (hf : ∀ s, s ⊆ f s)
    {s₀ : Finset α} {n : ℕ} (hbound : ((f^[n + 1]) s₀).card ≤ n) :
    f ((f^[n]) s₀) = (f^[n]) s₀ := by
  by_contra hne
  have hstep : ∀ k ≤ n, f ((f^[k]) s₀) ≠ (f^[k]) s₀ := by
    intro k hk hfix
    have h1 : (f^[n]) s₀ = (f^[k]) s₀ := by
      have hsub : n = (n - k) + k := by omega
      rw [hsub, Function.iterate_add_apply, Function.iterate_fixed hfix]
    exact hne (by rw [h1, hfix])
  have hgrow : ∀ k ≤ n + 1, k ≤ ((f^[k]) s₀).card := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hlt : ((f^[k]) s₀).card < ((f^[k + 1]) s₀).card := by
        rw [Function.iterate_succ_apply']
        exact card_lt_card (ssubset_iff_subset_ne.mpr ⟨hf _, (hstep k (by omega)).symm⟩)
      have hih := ih (by omega)
      omega
  have h1 := hgrow (n + 1) le_rfl
  omega

/-- An extensive map on `Finset α` preserving subsets of a finite universe `U` reaches a fixed
point after `U.card` iterations from any `s₀ ⊆ U`. -/
theorem iterate_fixed_of_subset {f : Finset α → Finset α} {s₀ U : Finset α}
    (hf : ∀ s, s ⊆ f s) (hbound : ∀ s, s ⊆ U → f s ⊆ U) (hs₀ : s₀ ⊆ U) :
    f ((f^[U.card]) s₀) = (f^[U.card]) s₀ := by
  have hsub : ∀ k, (f^[k]) s₀ ⊆ U := fun k => by
    induction k with
    | zero => exact hs₀
    | succ k ih => simpa only [Function.iterate_succ_apply'] using hbound _ ih
  exact iterate_fixed_of_card_le hf (card_le_card (hsub _))

end Finset
