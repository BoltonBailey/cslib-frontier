/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Words.Power
public import CslibFrontier.Foundations.Computability.MyhillNerodeMinimalDFAAndSyntacticMonoid
public import Mathlib.Data.Fintype.Prod

/-!
# Transition-monoid helpers for regular code-property decision procedures

Decision procedures for code properties of a regular language `M.accepts` (for example
`Cslib.Language.instDecidableIsNPSCodeTwoAccepts` and
`Cslib.Language.instDecidableIsNCodeTwoAccepts`) often quantify over words. Whether a word lies in
`M.accepts` depends only on its image in the finite transition monoid `M.TransMonoid`, and the
states reached on the powers `tᵏ` of a word form the orbit of a state under the transition of `t`.
This module provides the finite set of transitions, flagged by nonemptiness, and a one-letter
automaton that explores such an orbit by reachability.

## Main definitions

* `Cslib.Language.wordTransFinset`: the pairs `(w ≠ [], transition of w)` over all words `w`.
* `Cslib.Language.iterateDFA`: the automaton over `Unit` that applies a fixed map to its state.

## Main results

* `Cslib.Language.mem_wordTransFinset_iff`: membership in `wordTransFinset`.
* `Cslib.Language.reachesFrom_iterateDFA_iff`: reachability in `iterateDFA` is reachability on
  the orbit.
* `Cslib.Language.evalFrom_wordPow`: reading `tᵏ` iterates the state map of `t`.
-/

public section

namespace Cslib.Language

open DFA
open Cslib.ForMathlib.DFA (ReachesFrom)

variable {α σ : Type*}

/-- The automaton over the one-letter alphabet `Unit` that applies `f` to its state on every
letter. From `s`, it reaches exactly the states `f^[k] s`. -/
@[expose] def iterateDFA (f : σ → σ) (s : σ) : DFA Unit σ := ⟨fun q _ => f q, s, ∅⟩

/-- `iterateDFA f s` reaches a state satisfying `P` from `p` iff some iterate `f^[k] p` does. -/
theorem reachesFrom_iterateDFA_iff (f : σ → σ) (s p : σ) (P : σ → Prop) :
    ReachesFrom (iterateDFA f s) p P ↔ ∃ k : ℕ, P (f^[k] p) := by
  have h : ∀ (l : List Unit) (q : σ), (iterateDFA f s).evalFrom q l = f^[l.length] q := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons _ l ih => exact fun q => (ih (f q)).trans (Function.iterate_succ_apply f _ q).symm
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨l.length, h l p ▸ hl⟩
  · rintro ⟨k, hk⟩
    exact ⟨List.replicate k (), by rwa [h, List.length_replicate]⟩

/-- Reading the power `tᵏ` from `s` applies the state map of `t` to `s` `k` times. -/
theorem evalFrom_wordPow (M : DFA α σ) (s : σ) (t : List α) (k : ℕ) :
    M.evalFrom s (Combinatorics.Words.wordPow t k) = (fun q => M.evalFrom q t)^[k] s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Combinatorics.Words.wordPow_succ, evalFrom_of_append, ih,
      Function.iterate_succ_apply']

variable [Fintype α] [Fintype σ] [DecidableEq σ] (M : DFA α σ)


/-- The pairs `(decide (w ≠ []), M.wordToTrans w)` for all words `w`: the transition of the
empty word with flag `false`, and the transitions of words `a :: w` with flag `true`. -/
@[expose] def wordTransFinset : Finset (Bool × M.TransMonoid) :=
  insert (false, 1)
    (Finset.univ.image fun p : α × M.TransMonoid => (true, M.wordToTrans [p.1] * p.2))

/-- A pair lies in `wordTransFinset M` iff it is the flag and transition of some word. -/
theorem mem_wordTransFinset_iff (b : Bool) (T : M.TransMonoid) :
    (b, T) ∈ wordTransFinset M ↔ ∃ w : List α, decide (w ≠ []) = b ∧ M.wordToTrans w = T := by
  simp only [wordTransFinset, Finset.mem_insert, Prod.mk.injEq, Finset.mem_image,
    Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨a, T', ⟨rfl, rfl⟩⟩)
    · exact ⟨[], by simp⟩
    · obtain ⟨w, rfl⟩ := M.wordToTrans_surjective T'
      exact ⟨a :: w, by simp, by rw [← M.wordToTrans_append]; rfl⟩
  · rintro ⟨_ | ⟨a, w⟩, rfl, rfl⟩
    · exact Or.inl ⟨rfl, by simp⟩
    · exact Or.inr ⟨a, M.wordToTrans w, by simp, by rw [← M.wordToTrans_append]; rfl⟩

end Cslib.Language
