/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.AFA

/-!
# Language equations of an AFA

Yu [Yu1997, §2.3.2] writes an AFA `A` as a system of language equations, one per state:
`X_q = ∑_{a ∈ Σ} a · g_q(a, X) + ε_q`, where `g_q(a, ·)` is a Boolean function applied
pointwise to the languages `X = (X_p)_p` (union, intersection and complement), `+` and `∑` are
union, and `ε_q = λ` exactly for the final states (`ε_q = ∅` otherwise). The chapter states
that such a system has a unique solution, which is regular (Theorem 2.6), that the component of
the start state is `L(A)` (Theorem 2.7), and that every such system arises from an AFA
(Theorem 2.8).

Here a system is given by the data of an AFA, which is exactly Theorem 2.8: a family of Boolean
functions `g q a` and the set of states with `ε_q = λ`. Membership in `a · g_q(a, X)` is
membership of the tail in the Boolean combination, i.e. `a :: w ∈ X q ↔ g q a {p | w ∈ X p}`.

## Main definitions

* `Cslib.Automata.AFA.IsSolution A X`: the family `X : σ → Language α` solves the equations of
  `A`.
* `Cslib.Automata.AFA.stateLang A q`: the language accepted from state `q`.

## Main results

* `Cslib.Automata.AFA.isSolution_iff`: the state languages are the unique solution
  [Yu1997, Theorem 2.6].
* `Cslib.Automata.AFA.isRegular_of_isSolution`: over finitely many states the solution is regular
  [Yu1997, Theorem 2.6].
* `Cslib.Automata.AFA.eq_accepts_of_isSolution`: the start component of any solution is `L(A)`
  [Yu1997, Theorem 2.7]. Applied to the AFA `⟨q₀, accept, g⟩` built from a system, it is also
  Theorem 2.8: the component `X_{q₀}` is the language of an AFA.

## References

* [S. Yu, *Regular Languages*, Handbook of Formal Languages, Vol. 1, Ch. 2, §2.3.2][Yu1997]
-/

public section

universe u v

namespace Cslib.Automata.AFA

variable {α : Type u} {σ : Type v} (A : AFA α σ)

/-- The family `X` solves the language equations `X_q = ∑_a a · g_q(a, X) + ε_q` of `A`
[Yu1997, §2.3.2], where `ε_q = λ` exactly for the final states and the Boolean function `g q a`
acts pointwise on the languages `X p`. -/
@[expose] def IsSolution (X : σ → Language α) : Prop :=
  ∀ q, ([] ∈ X q ↔ q ∈ A.accept) ∧ ∀ a w, (a :: w ∈ X q ↔ A.g q a {p | w ∈ X p})

/-- The language accepted by `A` from the state `q`. -/
@[expose] def stateLang (q : σ) : Language α :=
  {w | q ∈ A.evalVec w A.accept}

theorem mem_stateLang {q : σ} {w : List α} : w ∈ A.stateLang q ↔ q ∈ A.evalVec w A.accept :=
  Iff.rfl

theorem stateLang_start : A.stateLang A.start = A.accepts :=
  rfl

theorem isSolution_stateLang : A.IsSolution A.stateLang :=
  fun _ => ⟨Iff.rfl, fun _ _ => Iff.rfl⟩

/-- **Unique solution** [Yu1997, §2.3.2, Theorem 2.6]: the state languages of `A` are the only
solution of its language equations. -/
theorem isSolution_iff {X : σ → Language α} : A.IsSolution X ↔ X = A.stateLang := by
  refine ⟨fun hX => ?_, fun h => h ▸ A.isSolution_stateLang⟩
  have key : ∀ w q, w ∈ X q ↔ w ∈ A.stateLang q := by
    intro w
    induction w with
    | nil => exact fun q => (hX q).1
    | cons a w ih =>
      intro q
      rw [(hX q).2, mem_stateLang, mem_evalVec_cons]
      exact iff_of_eq (congrArg _ (Set.ext ih))
  funext q
  exact Set.ext fun w => key w q

/-- **The start component** [Yu1997, §2.3.2, Theorem 2.7]: the component of the start state in a
solution of the equations of `A` is `L(A)`. -/
theorem eq_accepts_of_isSolution {X : σ → Language α} (hX : A.IsSolution X) :
    X A.start = A.accepts := by
  rw [A.isSolution_iff.mp hX, stateLang_start]

/-- **Regular solution** [Yu1997, §2.3.2, Theorem 2.6]: over finitely many states, every
component of the solution is regular. -/
theorem isRegular_of_isSolution [Finite σ] {X : σ → Language α} (hX : A.IsSolution X) (q : σ) :
    (X q).IsRegular := by
  rw [eq_accepts_of_isSolution (A := { A with start := q }) hX]
  exact AFA.isRegular_accepts _

end Cslib.Automata.AFA

end
