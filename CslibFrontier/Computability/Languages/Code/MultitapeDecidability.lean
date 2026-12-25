/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Dependence
public import CslibFrontier.Foundations.Computability.MyhillNerodeMinimalDFAAndSyntacticMonoid
public import Mathlib.Computability.NFA
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi

/-!
# Decidability through finite-state multi-tape automata

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §9, pp. 578–580] sketch an
automaton-based method, due to [62] of the chapter, for deciding whether a regular language is
independent with respect to an `(n + 1)`-dependence system `D`: express the dependent sets of at
most `n` elements as an `n`-ary relation `ω_D` accepted by a nondeterministic automaton with `n`
one-way input tapes, and decide emptiness of `ω_D ∩ L × ⋯ × L`. The chapter states the method
for automata with an abstract storage type whose emptiness problem is decidable (Theorems 9.3 and
9.4, p. 579) and gives no proof. This module proves both theorems for the storage type
*finite state* of Table 9.2 (p. 580), i.e. for `n`-tape one-way nondeterministic finite automata.
The proofs are original: a product construction and reachability.

## The automaton model

An `n`-tape automaton over `α` is a Mathlib `NFA` over the alphabet `TapeAction n α`: an action
`none` is an `ε`-move and `some (i, a)` reads the letter `a` from tape `i`. Every transition reads
at most one letter from one tape. The `n`-tuple read along an action sequence `w` has
`tapeWord i w` on tape `i`, and the automaton accepts the tuples read along its accepted action
sequences (`multitapeAccepts`). The chapter's accepted tuples consist of nonempty words (p. 578);
here empty components are allowed, which only enlarges the class of relations covered. For
`n = 2`, `Cslib.Automata.RationalTransducer` is a related model whose moves read a letter or `ε`
from an input and an output tape at once; no bridge between the two models is proved here.

The regular languages `L₁, …, Lₙ` of Theorem 9.3 and `L` of Theorem 9.4 are given by finite DFAs,
as for the decision procedures of Table 9.1. The second condition on `ω_D` (p. 579) asks that the
`k ≤ n` distinct elements of a dependent set appear as `(w_π(0), …, w_π(n-1))` for a map `π` of
`n` onto `k`; equivalently, the set is `Set.range t` for a tuple `t` in `ω_D`.

Here `D` is a system of sets of words in `X*`, while the chapter's dependence systems consist of
sets of nonempty words. For `n ≥ 1`, a source `(n + 1)`-dependence system `D` is recovered by also
declaring every set that contains `λ` dependent (still an `(n + 1)`-dependence system, with the
witness `{λ}`) and adding to the automaton the finite-state relation "some component is empty", so
that the second condition also covers these sets. For `n = 0` no extension is needed:
`IsNDependenceSystem 1 D` forces `D = ∅`, and the theorems here cover that case directly. The
prefix-code example in the test file supplies the needed tuples for the sets containing `λ` in its
own way: it accepts `(λ, λ)` and `(λ, w)` for `w ≠ λ`, and rejects `(w, λ)` for `w ≠ λ`.

## Main definitions

* `Cslib.Language.TapeAction`: the actions of an `n`-tape one-way automaton.
* `Cslib.Language.tapeWord`: the word read from one tape along an action sequence.
* `Cslib.Language.multitapeAccepts`: the `n`-ary relation accepted by an `n`-tape automaton.
* `Cslib.Language.multitapeProductDFA`: the product of an `n`-tape automaton with one DFA per
  tape.

## Main results

* `Cslib.Language.multitapeAccepts_inter_pi_nonempty_iff` and
  `Cslib.Language.instDecidableEqEmptyMultitapeAcceptsInterPi` (Theorem 9.3, finite-state
  storage): for an `n`-tape automaton `A` with finitely many states over a finite alphabet and
  finite DFAs `M₁, …, Mₙ`, it is decidable whether `L(A) ∩ L(M₁) × ⋯ × L(Mₙ)` is empty.
* `Cslib.Language.notMem_iff_inter_pi_eq_empty` (p. 579): for an `(n + 1)`-dependence system `D`
  and a relation `ω` with the two properties listed on p. 579, a set `L` is `D`-independent iff
  `ω ∩ Lⁿ = ∅`.
* `Cslib.Language.decidableNotMemAcceptsOfMultitape` (Theorem 9.4, finite-state storage): if
  `ω_D` is accepted by a finite-state `n`-tape automaton, then `D`-independence of the language of
  a finite DFA is decidable.

The test file `CslibFrontierTests.Computability.Languages.RegularCodeProperties` instantiates
Theorem 9.4 for prefix codes (a finite-state row of Table 9.2, `n = 2`) with a two-tape
automaton for proper-prefix pairs and the pair `(λ, λ)`, and runs both theorems on both outcomes.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

@[expose] public section

namespace Cslib.Language

open Cslib.ForMathlib.DFA

variable {n : ℕ} {α Q : Type*} {σ : Fin n → Type*}

/-- The actions of an `n`-tape one-way automaton over `α`: `none` is an `ε`-move and
`some (i, a)` reads the letter `a` from tape `i`. -/
abbrev TapeAction (n : ℕ) (α : Type*) := Option (Fin n × α)

/-- The word read from tape `i` along the action sequence `w`. -/
def tapeWord (i : Fin n) (w : List (TapeAction n α)) : List α :=
  w.filterMap fun o => o.bind fun p => if p.1 = i then some p.2 else none

@[simp]
theorem tapeWord_nil (i : Fin n) : tapeWord i ([] : List (TapeAction n α)) = [] := rfl

@[simp]
theorem tapeWord_cons_none (i : Fin n) (w : List (TapeAction n α)) :
    tapeWord i (none :: w) = tapeWord i w := rfl

@[simp]
theorem tapeWord_cons_some (i j : Fin n) (a : α) (w : List (TapeAction n α)) :
    tapeWord i (some (j, a) :: w) = if j = i then a :: tapeWord i w else tapeWord i w := by
  simp only [tapeWord, List.filterMap_cons, Option.bind_some]
  split_ifs <;> rfl

theorem tapeWord_cons (i : Fin n) (a : TapeAction n α) (w : List (TapeAction n α)) :
    tapeWord i (a :: w) = tapeWord i [a] ++ tapeWord i w := by
  rcases a with _ | ⟨j, a⟩
  · rfl
  · simp only [tapeWord_cons_some, tapeWord_nil]
    split_ifs <;> rfl

/-- The `n`-ary relation accepted by an `n`-tape automaton `A`: the tuples of words read on the
tapes along the action sequences accepted by `A`. -/
def multitapeAccepts (A : NFA (TapeAction n α) Q) : Set (Fin n → List α) :=
  {t | ∃ w ∈ A.accepts, ∀ i, tapeWord i w = t i}

/-! ### Theorem 9.3 -/

section Product

variable (A : NFA (TapeAction n α) Q) [∀ q a, DecidablePred (· ∈ A.step q a)]
  (M : ∀ i, DFA α (σ i))

/-- The product of an `n`-tape automaton `A` with DFAs `M i` on its tapes, as a DFA reading pairs
of an action and a successor state of `A` (a guessed transition), started at `p`. The DFA states
track the state of `A` and of every `M i`; `none` is a dead state for impossible transitions. -/
def multitapeProductDFA (p : Option (Q × ∀ i, σ i)) :
    DFA (TapeAction n α × Q) (Option (Q × ∀ i, σ i)) where
  step x b := x.bind fun p => if b.2 ∈ A.step p.1 b.1 then
    some (b.2, fun i => (M i).evalFrom (p.2 i) (tapeWord i [b.1])) else none
  start := p
  accept := {x | ∃ p ∈ x, p.1 ∈ A.accept ∧ ∀ i, p.2 i ∈ (M i).accept}

instance [DecidablePred (· ∈ A.accept)] [∀ i, DecidablePred (· ∈ (M i).accept)]
    (p₀ : Option (Q × ∀ i, σ i)) : DecidablePred (· ∈ (multitapeProductDFA A M p₀).accept)
  | none => isFalse (by rintro ⟨_, ⟨⟩, _⟩)
  | some p => decidable_of_iff (p.1 ∈ A.accept ∧ ∀ i, p.2 i ∈ (M i).accept)
    ⟨fun h => ⟨p, rfl, h⟩, by
      rintro ⟨p', hp', h⟩
      obtain rfl := Option.mem_some_iff.mp hp'
      exact h⟩

variable {A M}

private theorem evalFrom_none (p₀ : Option (Q × ∀ i, σ i)) (v : List (TapeAction n α × Q)) :
    (multitapeProductDFA A M p₀).evalFrom none v = none := by
  induction v with
  | nil => rfl
  | cons b v ih => exact ih

private theorem path_of_evalFrom (p₀ : Option (Q × ∀ i, σ i)) (v : List (TapeAction n α × Q))
    (q q' : Q) (s s' : ∀ i, σ i)
    (h : (multitapeProductDFA A M p₀).evalFrom (some (q, s)) v = some (q', s')) :
    Nonempty (A.Path q q' (v.map Prod.fst)) ∧
      s' = fun i => (M i).evalFrom (s i) (tapeWord i (v.map Prod.fst)) := by
  induction v generalizing q s with
  | nil =>
    simp only [DFA.evalFrom_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨NFA.Path.nil q⟩, rfl⟩
  | cons b v ih =>
    rw [DFA.evalFrom_cons] at h
    change (multitapeProductDFA A M p₀).evalFrom (if b.2 ∈ A.step q b.1 then
      some (b.2, fun i => (M i).evalFrom (s i) (tapeWord i [b.1])) else none) v = _ at h
    split_ifs at h with hb
    · obtain ⟨⟨P⟩, hs⟩ := ih _ _ h
      refine ⟨⟨NFA.Path.cons _ _ _ _ _ hb P⟩, hs.trans (funext fun i => ?_)⟩
      rw [List.map_cons, tapeWord_cons i b.1 (v.map Prod.fst), DFA.evalFrom_of_append]
    · rw [evalFrom_none] at h
      cases h

private theorem evalFrom_of_path (p₀ : Option (Q × ∀ i, σ i)) {q q' : Q}
    {w : List (TapeAction n α)} (P : A.Path q q' w) (s : ∀ i, σ i) :
    ∃ v : List (TapeAction n α × Q), v.map Prod.fst = w ∧
      (multitapeProductDFA A M p₀).evalFrom (some (q, s)) v =
        some (q', fun i => (M i).evalFrom (s i) (tapeWord i w)) := by
  induction P generalizing s with
  | nil q => exact ⟨[], rfl, rfl⟩
  | cons t q u a x ht P ih =>
    obtain ⟨v, hv, he⟩ := ih fun i => (M i).evalFrom (s i) (tapeWord i [a])
    refine ⟨(a, t) :: v, by simp [hv], ?_⟩
    have hstep : (multitapeProductDFA A M p₀).step (some (q, s)) (a, t) =
        some (t, fun i => (M i).evalFrom (s i) (tapeWord i [a])) := by
      simp [multitapeProductDFA, ht]
    rw [DFA.evalFrom_cons, hstep, he]
    congr 2
    funext i
    rw [← DFA.evalFrom_of_append, ← tapeWord_cons]

/-- `L(A) ∩ L(M₁) × ⋯ × L(Mₙ)` is nonempty iff, for some start state `q` of `A`, the product DFA
started at `q` and the start states of the `M i` accepts some word. -/
theorem multitapeAccepts_inter_pi_nonempty_iff :
    (multitapeAccepts A ∩ Set.univ.pi fun i => ((M i).accepts : Set (List α))).Nonempty ↔
      ∃ q ∈ A.start, ∃ v, v ∈ (multitapeProductDFA A M
        (some (q, fun i => (M i).start))).accepts := by
  constructor
  · rintro ⟨t, ⟨w, hw, ht⟩, hM⟩
    obtain ⟨q, hq, q', hq', ⟨P⟩⟩ := NFA.accepts_iff_exists_path.mp hw
    obtain ⟨v, -, he⟩ := evalFrom_of_path (M := M) (some (q, fun i => (M i).start)) P
      fun i => (M i).start
    refine ⟨q, hq, v, ?_⟩
    change (multitapeProductDFA A M _).evalFrom (some (q, fun i => (M i).start)) v ∈
      (multitapeProductDFA A M (some (q, fun i => (M i).start))).accept
    rw [he]
    refine ⟨_, rfl, hq', fun i => ?_⟩
    change (M i).evalFrom (M i).start (tapeWord i w) ∈ (M i).accept
    rw [ht i]
    exact hM i (Set.mem_univ i)
  · rintro ⟨q, hq, v, hv⟩
    obtain ⟨⟨q', s'⟩, he, hq', hs'⟩ := hv
    obtain ⟨⟨P⟩, rfl⟩ := path_of_evalFrom _ v q q' _ s' he
    exact ⟨fun i => tapeWord i (v.map Prod.fst),
      ⟨_, NFA.accepts_iff_exists_path.mpr ⟨q, hq, q', hq', ⟨P⟩⟩, fun _ => rfl⟩,
      fun i _ => hs' i⟩

end Product

/-- **Jürgensen–Konstantinidis, Theorem 9.3 (finite-state storage).** For an `n`-tape automaton
`A` with finitely many states over a finite alphabet and finite DFAs `M₁, …, Mₙ`, emptiness of
`L(A) ∩ L(M₁) × ⋯ × L(Mₙ)` is decidable. -/
instance instDecidableEqEmptyMultitapeAcceptsInterPi [Fintype α] [Fintype Q] [DecidableEq Q]
    (A : NFA (TapeAction n α) Q) [∀ q a, DecidablePred (· ∈ A.step q a)]
    [DecidablePred (· ∈ A.start)] [DecidablePred (· ∈ A.accept)]
    [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)] (M : ∀ i, DFA α (σ i))
    [∀ i, DecidablePred (· ∈ (M i).accept)] :
    Decidable (multitapeAccepts A ∩ (Set.univ.pi fun i => ((M i).accepts : Set (List α))) =
      ∅) :=
  decidable_of_iff (¬ ∃ q ∈ A.start, ∃ v, v ∈ (multitapeProductDFA A M
      (some (q, fun i => (M i).start))).accepts) <| by
    rw [← multitapeAccepts_inter_pi_nonempty_iff, Set.not_nonempty_iff_eq_empty]

/-! ### Theorem 9.4 -/

/-- [JurgensenKonstantinidis1997, p. 579] Let `D` be an `(n + 1)`-dependence system and `ω` an
`n`-ary relation such that the components of every tuple in `ω` form a dependent set, and every
dependent set with at most `n` elements is the set of components of a tuple in `ω`. Then `L` is
`D`-independent iff `ω ∩ Lⁿ = ∅`. The chapter states this for languages; it holds over any
ambient type `S`. -/
theorem notMem_iff_inter_pi_eq_empty {S : Type*} {D : Set (Set S)} {ω : Set (Fin n → S)}
    (hD : IsNDependenceSystem (n + 1) D) (hω : ∀ t ∈ ω, Set.range t ∈ D)
    (hωD : ∀ L ∈ D, L.encard ≤ n → ∃ t ∈ ω, Set.range t = L) (L : Set S) :
    L ∉ D ↔ ω ∩ (Set.univ.pi fun _ => L) = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, not_iff_not]
  constructor
  · intro hL
    obtain ⟨L', hL', hcard, -, hL'D⟩ := (hD L).mp hL
    obtain ⟨t, ht, rfl⟩ := hωD L' hL'D (Order.le_of_lt_add_one hcard)
    exact ⟨t, ht, fun i _ => hL' (Set.mem_range_self i)⟩
  · rintro ⟨t, ht, htL⟩
    refine hD.isDependenceSystem.mem_of_subset (hω t ht) ?_
    rintro _ ⟨i, rfl⟩
    exact htL i (Set.mem_univ i)

/-- **Jürgensen–Konstantinidis, Theorem 9.4 (finite-state storage).** Let `D` be an
`(n + 1)`-dependence system and `A` an `n`-tape automaton with finitely many states whose relation
satisfies the two conditions on `ω_D` of p. 579. Then `D`-independence of the language of a finite
DFA is decidable. -/
def decidableNotMemAcceptsOfMultitape [Fintype α] [Fintype Q] [DecidableEq Q]
    {D : Set (Set (List α))} (A : NFA (TapeAction n α) Q)
    [∀ q a, DecidablePred (· ∈ A.step q a)] [DecidablePred (· ∈ A.start)]
    [DecidablePred (· ∈ A.accept)] (hD : IsNDependenceSystem (n + 1) D)
    (hω : ∀ t ∈ multitapeAccepts A, Set.range t ∈ D)
    (hωD : ∀ L ∈ D, L.encard ≤ n → ∃ t ∈ multitapeAccepts A, Set.range t = L)
    {τ : Type*} [Fintype τ] [DecidableEq τ] (M : DFA α τ) [DecidablePred (· ∈ M.accept)] :
    Decidable ((M.accepts : Set (List α)) ∉ D) :=
  decidable_of_iff _ (notMem_iff_inter_pi_eq_empty hD hω hωD M.accepts).symm

end Cslib.Language
