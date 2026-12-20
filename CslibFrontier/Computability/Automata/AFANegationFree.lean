/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.AFA

/-!
# AFA without negations

An AFA is *without negations* [Yu1997, §2.3.3] if each function `g q a` is built from `∧` and
`∨` only, i.e. is a monotone Boolean function of the vector of results. Yu's Theorem 2.10 states
that every AFA with state set `Q` has an equivalent AFA without negations with at most `2|Q|`
states, and Theorem 2.11 that a negation-free AFA with `k` states has an equivalent one with
`k + 1` states and one final state (two if the empty word is accepted).

## Main definitions

* `Cslib.Automata.AFA.IsMonotone`: every `g q a` is monotone (the negation-free AFA of the
  chapter).
* `Cslib.Automata.AFA.dualRail`: the AFA on `σ × Bool` whose state `(q, b)` computes whether `q`
  computes `b`.
* `Cslib.Automata.AFA.withFinal`: a negation-free AFA with one more state that is final, so that
  at most the start state stays final besides it.

## Main results

* `Cslib.Automata.AFA.accepts_dualRail`, `Cslib.Automata.AFA.dualRail_isMonotone`,
  `Cslib.Automata.AFA.exists_isMonotone_accepts_eq`: [Yu1997, §2.3.3, Theorem 2.10].
* `Cslib.Automata.AFA.accepts_withFinal`, `Cslib.Automata.AFA.withFinal_isMonotone`,
  `Cslib.Automata.AFA.exists_isMonotone_accepts_eq_option`: [Yu1997, §2.3.3, Theorem 2.11].

## Implementation notes

The state `(q, true)` computes the result of `q` and `(q, false)` its negation. Reading `a`, the
state `(q, b)` checks that some vector `v` with `g q a v = b` is *witnessed*: every `p ∈ v` has
`(p, true)` true and every `p ∉ v` has `(p, false)` true. This is monotone in the vector of
`σ × Bool`. On consistent vectors (exactly one of `(p, true)`, `(p, false)` is true for each `p`)
the only witnessed `v` is the vector of `A` itself, so the result is that of `A`.

For Theorem 2.11, the new state `none` computes "the remaining input is empty". On the last
letter `some q` applies `g q a` to `A`'s accepting vector; elsewhere it applies `g q a` to the
vector of the old states. Monotonicity of `A` makes the disjunction of the two cases harmless.

## References

* [S. Yu, *Regular Languages*, Handbook of Formal Languages, Vol. 1, Ch. 2, §2.3.3][Yu1997]
-/

public section

universe u v

namespace Cslib.Automata.AFA

variable {α : Type u} {σ : Type v} (A : AFA α σ)

/-- An AFA *without negations* [Yu1997, §2.3.3]: every transition function `g q a` is monotone in
the vector of results. -/
@[expose] def IsMonotone : Prop :=
  ∀ q a (u u' : Set σ), u ⊆ u' → A.g q a u → A.g q a u'

/-- The negation-free AFA of [Yu1997, Theorem 2.10]: the state `(q, b)` computes whether `q`
computes `b`. -/
@[expose] def dualRail : AFA α (σ × Bool) where
  start := (A.start, true)
  accept := {x | (x.1 ∈ A.accept) = x.2}
  g x a U := ∃ v : Set σ, (A.g x.1 a v ↔ x.2 = true) ∧ (∀ p ∈ v, (p, true) ∈ U) ∧
    ∀ p ∉ v, (p, false) ∈ U

theorem dualRail_isMonotone : A.dualRail.IsMonotone := by
  rintro x a U U' hUU' ⟨v, hv, h1, h2⟩
  exact ⟨v, hv, fun p hp => hUU' (h1 p hp), fun p hp => hUU' (h2 p hp)⟩

/-- The vectors of `A.dualRail` encode those of `A` with both polarities. -/
private theorem evalVec_dualRail (w : List α) :
    A.dualRail.evalVec w A.dualRail.accept = {x | (x.1 ∈ A.evalVec w A.accept) = x.2} := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    ext ⟨q, b⟩
    simp only [mem_evalVec_cons, ih, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv, h1, h2⟩
      have : v = A.evalVec w A.accept := by
        ext p
        by_cases hp : p ∈ v
        · simpa [hp] using h1 p hp
        · simpa [hp] using h2 p hp
      subst this
      cases b <;> simpa using hv
    · intro h
      refine ⟨A.evalVec w A.accept, ?_, fun p hp => by simpa using hp,
        fun p hp => by simpa using hp⟩
      cases b <;> simpa [eq_comm] using h

theorem accepts_dualRail : A.dualRail.accepts = A.accepts := by
  ext w
  rw [mem_accepts, mem_accepts, evalVec_dualRail]
  simp [dualRail]

/-- **Removing negations** [Yu1997, §2.3.3, Theorem 2.10]: every AFA with state set `σ` has an
equivalent AFA without negations on `σ × Bool`, i.e. with twice as many states. -/
theorem exists_isMonotone_accepts_eq :
    ∃ B : AFA α (σ × Bool), B.IsMonotone ∧ B.accepts = A.accepts :=
  ⟨A.dualRail, A.dualRail_isMonotone, A.accepts_dualRail⟩

/-- The AFA of [Yu1997, Theorem 2.11] for a negation-free AFA `A`: a new state `none` is true
exactly on the empty suffix and is the only final state besides the start state (the latter only
if `A` accepts the empty word). On the last letter, `some q` reads `none` and applies `g q a` to
`A`'s accepting vector. -/
@[expose] def withFinal : AFA α (Option σ) where
  start := some A.start
  accept := {o | o = none ∨ (o = some A.start ∧ A.start ∈ A.accept)}
  g o a U := match o with
    | none => False
    | some q => (none ∈ U ∧ A.g q a A.accept) ∨ A.g q a {p | some p ∈ U}

theorem withFinal_isMonotone (hA : A.IsMonotone) : A.withFinal.IsMonotone := by
  rintro (_ | q) a U U' hUU' h
  · exact h
  · rcases h with ⟨hn, hg⟩ | hg
    · exact Or.inl ⟨hUU' hn, hg⟩
    · exact Or.inr (hA q a _ _ (fun p hp => hUU' hp) hg)

private theorem evalVec_withFinal (hA : A.IsMonotone) (w : List α) :
    (none ∈ A.withFinal.evalVec w A.withFinal.accept ↔ w = []) ∧
      ∀ q, some q ∈ A.withFinal.evalVec w A.withFinal.accept ↔
        q ∈ A.evalVec w A.accept ∧ (w = [] → q = A.start) := by
  induction w with
  | nil => simp [withFinal, and_comm]
  | cons a w ih =>
    refine ⟨by simp [withFinal], fun q => ?_⟩
    simp only [mem_evalVec_cons, reduceCtorEq, IsEmpty.forall_iff, and_true]
    change (none ∈ _ ∧ _) ∨ _ ↔ _
    rcases eq_or_ne w [] with rfl | hw
    · refine ⟨fun h => h.elim (·.2) fun h => hA q a _ _ (fun p hp => ?_) h,
        fun h => Or.inl ⟨ih.1.mpr rfl, h⟩⟩
      exact ((ih.2 p).mp hp).1
    · rw [show {p | some p ∈ A.withFinal.evalVec w A.withFinal.accept} = A.evalVec w A.accept by
        ext p
        simp [ih.2 p, hw]]
      simp [ih.1, hw]

theorem accepts_withFinal (hA : A.IsMonotone) : A.withFinal.accepts = A.accepts := by
  ext w
  rw [mem_accepts, mem_accepts]
  exact ((A.evalVec_withFinal hA w).2 A.start).trans (and_iff_left fun _ => rfl)

/-- **One final state** [Yu1997, §2.3.3, Theorem 2.11]: a negation-free AFA with state set `σ`
has an equivalent negation-free AFA on `Option σ` (one more state) whose final states lie in
`{none, B.start}`: exactly one final state `none` if the empty word is not accepted, and at most
two otherwise. -/
theorem exists_isMonotone_accepts_eq_option (hA : A.IsMonotone) :
    ∃ B : AFA α (Option σ), B.IsMonotone ∧ B.accepts = A.accepts ∧
      B.accept ⊆ {none, B.start} ∧ ([] ∉ A.accepts → B.accept = {none}) := by
  refine ⟨A.withFinal, A.withFinal_isMonotone hA, A.accepts_withFinal hA, ?_, fun h => ?_⟩
  · rintro o (rfl | ⟨rfl, -⟩) <;> simp [withFinal]
  · ext o
    simp only [withFinal, Set.mem_ofPred_eq, Set.mem_singleton_iff, or_iff_left_iff_imp]
    exact fun h' => absurd h'.2 h

end Cslib.Automata.AFA

end
