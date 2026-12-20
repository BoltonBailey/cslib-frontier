/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.RegularFreeness
public import CslibFrontier.Computability.Languages.Code.Semaphore
public import Mathlib.Data.Fintype.Powerset

/-!
# Deciding p-infix, s-infix and semaphore codes for regular languages

Table 9.1 of Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §9, p. 576] lists the
classes `L_rsema`, `L_pi`, `L_lsema` and `L_si` of right semaphore codes, p-infix codes, left
semaphore codes and s-infix codes as decidable for regular languages (the classes are defined on
pp. 556–557). This module proves these four entries: for a finite DFA `M` over a finite alphabet,
it is decidable whether `M.accepts` is p-infix, s-infix, a right semaphore code or a left
semaphore code.

As for prefix and infix codes (`Cslib.Language.isPrefixFree_accepts_iff`), each property fails
exactly when a pattern of states is reachable. The semaphore conditions `X* K ⊆ K X*` and
`K X* ⊆ X* K` also need to know whether a word has a prefix, respectively a suffix, in
`M.accepts`. Two auxiliary automata track this: `rightIdealDFA M` makes the accepting states of
`M` absorbing, and `leftIdealDFA M` runs `M` from every position of the input at once (a subset
construction on `Finset σ`).

The p-infix and s-infix predicates admit `{[]}`; for the table's convention of codes in `X⁺`,
also require `M.start ∉ M.accept`. The semaphore predicates exclude the empty word themselves.
The source assumes an alphabet with `|X| > 1` [JurgensenKonstantinidis1997, p. 522]; the results
here hold for every finite alphabet.

## Main results

* `Cslib.Language.isPInfix_accepts_iff`, `Cslib.Language.isSInfix_accepts_iff`,
  `Cslib.Language.isRightSemaphore_accepts_iff`, `Cslib.Language.isLeftSemaphore_accepts_iff`:
  automaton characterizations.
* `Cslib.Language.instDecidableIsPInfixAccepts`, `Cslib.Language.instDecidableIsSInfixAccepts`,
  `Cslib.Language.instDecidableIsRightSemaphoreAccepts`,
  `Cslib.Language.instDecidableIsLeftSemaphoreAccepts`: the four decision procedures.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open InformationTheory DFA
open Cslib.ForMathlib.DFA (ReachesFrom evalFrom_inter)

variable {α : Type*} {σ : Type*} (M : DFA α σ)

/-- `M.accepts` is p-infix iff no run of `M` from the start state, after reading an accepted word
`v` from the start state in a second copy of `M`, can still be extended by a nonempty word to an
accepting state. -/
theorem isPInfix_accepts_iff :
    IsPInfix M.accepts ↔ ∀ p : σ, ReachesFrom M M.start (· = p) →
      ¬ReachesFrom (M.inter M) (M.start, p)
        (fun s => s.1 ∈ M.accept ∧ ∃ a : α, ReachesFrom M (M.step s.2 a) (· ∈ M.accept)) := by
  constructor
  · rintro h _ ⟨u, rfl⟩ ⟨v, hv⟩
    rw [evalFrom_inter] at hv
    obtain ⟨hv, a, t, ht⟩ := hv
    have hy : u ++ v ++ a :: t ∈ M.accepts := by
      rw [mem_accepts, eval, evalFrom_of_append, evalFrom_of_append, evalFrom_cons]
      exact ht
    exact List.cons_ne_nil _ _ (h v hv u _ hy)
  · intro h v hv u₁ u₂ hy
    rcases u₂ with _ | ⟨a, t⟩
    · rfl
    · replace hy : M.evalFrom M.start (u₁ ++ v ++ a :: t) ∈ M.accept := hy
      rw [evalFrom_of_append, evalFrom_of_append, evalFrom_cons] at hy
      refine (h _ ⟨u₁, rfl⟩ ⟨v, ?_⟩).elim
      rw [evalFrom_inter]
      exact ⟨hv, a, t, hy⟩

/-- `M.accepts` is s-infix iff no accepted word occurs after a nonempty prefix of another
accepted word. -/
theorem isSInfix_accepts_iff :
    IsSInfix M.accepts ↔ ∀ a : α, ∀ p : σ, ReachesFrom M (M.step M.start a) (· = p) →
      ¬ReachesFrom (M.inter M) (M.start, p)
        (fun s => s.1 ∈ M.accept ∧ ReachesFrom M s.2 (· ∈ M.accept)) := by
  constructor
  · rintro h a _ ⟨s, rfl⟩ ⟨x, hx⟩
    rw [evalFrom_inter] at hx
    obtain ⟨hx, t, ht⟩ := hx
    have hy : (a :: s) ++ x ++ t ∈ M.accepts := by
      rw [mem_accepts, eval, evalFrom_of_append, evalFrom_of_append, evalFrom_cons]
      exact ht
    exact List.cons_ne_nil _ _ (h x hx _ t hy)
  · intro h v hv u₁ u₂ hy
    rcases u₁ with _ | ⟨a, s⟩
    · rfl
    · replace hy : M.evalFrom M.start ((a :: s) ++ v ++ u₂) ∈ M.accept := hy
      rw [evalFrom_of_append, evalFrom_of_append, evalFrom_cons] at hy
      refine (h a _ ⟨s, rfl⟩ ⟨v, ?_⟩).elim
      rw [evalFrom_inter]
      exact ⟨hv, u₂, hy⟩

section Ideals

variable [DecidablePred (· ∈ M.accept)]

/-- The automaton `M` with every accepting state made absorbing. From the start state it accepts
the words with a prefix in `M.accepts`, that is, the right ideal `M.accepts X*`
(`evalFrom_rightIdealDFA_mem_accept_iff`). -/
@[expose] def rightIdealDFA : DFA α σ where
  step q a := if q ∈ M.accept then q else M.step q a
  start := M.start
  accept := M.accept

/-- A run of `rightIdealDFA M` ends in an accepting state iff a prefix of the input leads `M` to
an accepting state. -/
theorem evalFrom_rightIdealDFA_mem_accept_iff (q : σ) (w : List α) :
    (rightIdealDFA M).evalFrom q w ∈ M.accept ↔
      ∃ u x, w = u ++ x ∧ M.evalFrom q u ∈ M.accept := by
  induction w generalizing q with
  | nil => simp
  | cons a w ih =>
    rw [evalFrom_cons]
    by_cases hq : q ∈ M.accept
    · have hstep : (rightIdealDFA M).step q a = q := by simp [rightIdealDFA, hq]
      rw [hstep, ih]
      exact ⟨fun _ => ⟨[], a :: w, rfl, hq⟩, fun _ => ⟨[], w, rfl, hq⟩⟩
    · have hstep : (rightIdealDFA M).step q a = M.step q a := by simp [rightIdealDFA, hq]
      rw [hstep, ih]
      constructor
      · rintro ⟨u, x, rfl, hu⟩
        exact ⟨a :: u, x, rfl, hu⟩
      · rintro ⟨_ | ⟨b, u⟩, x, he, hu⟩
        · exact (hq hu).elim
        · obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.mp he
          exact ⟨u, x, rfl, hu⟩

end Ideals

/-- The subset automaton that runs `M` from every position of the input. From the start state
`{M.start}` it accepts the words with a suffix in `M.accepts`, that is, the left ideal
`X* M.accepts` (`mem_eval_leftIdealDFA_iff`). -/
@[expose] def leftIdealDFA [DecidableEq σ] : DFA α (Finset σ) where
  step S a := insert M.start (S.image (M.step · a))
  start := {M.start}
  accept := {S | ∃ q ∈ S, q ∈ M.accept}

/-- After reading `w`, `leftIdealDFA M` holds exactly the states that `M` reaches on the suffixes
of `w`. -/
theorem mem_eval_leftIdealDFA_iff [DecidableEq σ] (w : List α) (q : σ) :
    q ∈ (leftIdealDFA M).eval w ↔ ∃ x v, w = x ++ v ∧ M.eval v = q := by
  induction w using List.reverseRecOn generalizing q with
  | nil =>
    change q ∈ ({M.start} : Finset σ) ↔ _
    simp [eq_comm]
  | append_singleton w a ih =>
    rw [eval_append_singleton]
    change q ∈ insert M.start (((leftIdealDFA M).eval w).image (M.step · a)) ↔ _
    simp only [Finset.mem_insert, Finset.mem_image, ih]
    constructor
    · rintro (rfl | ⟨_, ⟨x, v, rfl, rfl⟩, rfl⟩)
      · exact ⟨w ++ [a], [], by simp, rfl⟩
      · exact ⟨x, v ++ [a], by simp, eval_append_singleton _ _ _⟩
    · rintro ⟨x, v, he, rfl⟩
      rcases List.eq_nil_or_concat v with rfl | ⟨v, b, rfl⟩
      · exact Or.inl rfl
      · rw [List.concat_eq_append, ← List.append_assoc] at he
        obtain ⟨rfl, hab⟩ := List.append_inj' he rfl
        cases List.singleton_inj.mp hab
        rw [List.concat_eq_append]
        exact Or.inr ⟨_, ⟨x, v, rfl, rfl⟩, (eval_append_singleton _ _ _).symm⟩

/-- `M.accepts` is a right semaphore code iff it excludes the empty word, is prefix-free, and no
word `u k` with `k` accepted avoids every accepted prefix. The last condition runs `M` on `k`
alongside `rightIdealDFA M` on `u k`. -/
theorem isRightSemaphore_accepts_iff [DecidablePred (· ∈ M.accept)] :
    IsRightSemaphore M.accepts ↔ M.start ∉ M.accept ∧ IsPrefixFree M.accepts ∧
      ∀ p : σ, ReachesFrom (rightIdealDFA M) M.start (· = p) →
        ¬ReachesFrom (M.inter (rightIdealDFA M)) (M.start, p)
          (fun s => s.1 ∈ M.accept ∧ s.2 ∉ M.accept) := by
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro h _ ⟨u, rfl⟩ ⟨k, hk⟩
    rw [evalFrom_inter] at hk
    obtain ⟨hk, hn⟩ := hk
    obtain ⟨k', hk', x, he⟩ := h u k hk
    rw [← evalFrom_of_append, evalFrom_rightIdealDFA_mem_accept_iff] at hn
    exact hn ⟨k', x, he, hk'⟩
  · intro h u k hk
    have hacc : (rightIdealDFA M).evalFrom M.start (u ++ k) ∈ M.accept := by
      by_contra hn
      refine h _ ⟨u, rfl⟩ ⟨k, ?_⟩
      rw [evalFrom_inter, ← evalFrom_of_append]
      exact ⟨hk, hn⟩
    obtain ⟨k', x, he, hk'⟩ := (evalFrom_rightIdealDFA_mem_accept_iff M _ _).mp hacc
    exact ⟨k', hk', x, he⟩

/-- `M.accepts` is a left semaphore code iff it excludes the empty word, is suffix-free, and no
word `k u` with `k` accepted avoids every accepted suffix. The last condition runs `M` on `k`
alongside `leftIdealDFA M` on `k u`. -/
theorem isLeftSemaphore_accepts_iff [DecidableEq σ] :
    IsLeftSemaphore M.accepts ↔ M.start ∉ M.accept ∧ IsSuffixFree M.accepts ∧
      ¬ReachesFrom (M.inter (leftIdealDFA M)) (M.start, {M.start})
        (fun s => s.1 ∈ M.accept ∧
          ReachesFrom (leftIdealDFA M) s.2 (fun S => ∀ q ∈ S, q ∉ M.accept)) := by
  have key : ∀ k u : List α, (∃ q ∈ (leftIdealDFA M).eval (k ++ u), q ∈ M.accept) ↔
      ∃ k' ∈ M.accepts, ∃ x, k ++ u = x ++ k' := by
    refine fun k u => ⟨fun ⟨q, hq, hacc⟩ => ?_, fun ⟨v, hv, x, he⟩ =>
      ⟨_, (mem_eval_leftIdealDFA_iff M _ _).mpr ⟨x, v, he, rfl⟩, hv⟩⟩
    obtain ⟨x, v, he, rfl⟩ := (mem_eval_leftIdealDFA_iff M _ _).mp hq
    exact ⟨v, hacc, x, he⟩
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro h ⟨k, hk⟩
    rw [evalFrom_inter] at hk
    obtain ⟨hk, u, hu⟩ := hk
    obtain ⟨k', hk', x, he⟩ := h k u hk
    rw [← evalFrom_of_append] at hu
    obtain ⟨q, hq, hacc⟩ := (key k u).mpr ⟨k', hk', x, he⟩
    exact hu q hq hacc
  · intro h k u hk
    by_contra hn
    refine h ⟨k, ?_⟩
    rw [evalFrom_inter]
    refine ⟨hk, u, fun q hq hacc => hn ((key k u).mp ⟨q, ?_, hacc⟩)⟩
    rwa [← evalFrom_of_append] at hq

variable [Fintype α] [Fintype σ] [DecidableEq σ] [DecidablePred (· ∈ M.accept)]

/-- **[JurgensenKonstantinidis1997, Table 9.1]** It is decidable whether a regular language is
p-infix. The predicate admits `{[]}`. -/
instance instDecidableIsPInfixAccepts : Decidable (IsPInfix M.accepts) :=
  decidable_of_iff _ (isPInfix_accepts_iff M).symm

/-- **[JurgensenKonstantinidis1997, Table 9.1]** It is decidable whether a regular language is
s-infix. The predicate admits `{[]}`. -/
instance instDecidableIsSInfixAccepts : Decidable (IsSInfix M.accepts) :=
  decidable_of_iff _ (isSInfix_accepts_iff M).symm

/-- **[JurgensenKonstantinidis1997, Table 9.1]** It is decidable whether a regular language is a
right semaphore code. -/
instance instDecidableIsRightSemaphoreAccepts : Decidable (IsRightSemaphore M.accepts) :=
  decidable_of_iff _ (isRightSemaphore_accepts_iff M).symm

/-- **[JurgensenKonstantinidis1997, Table 9.1]** It is decidable whether a regular language is a
left semaphore code. -/
instance instDecidableIsLeftSemaphoreAccepts : Decidable (IsLeftSemaphore M.accepts) :=
  decidable_of_iff _ (isLeftSemaphore_accepts_iff M).symm

end Cslib.Language
