/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.SyntacticMonoid
public import CslibFrontier.Foundations.Computability.MyhillNerodeMinimalDFAAndSyntacticMonoid
import CslibFrontier.Computability.Languages.SyntacticMonoid

/-!
# Deciding invariant predicates on regular languages

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, Proposition 8.1(2), p. 569] state
that if a predicate `P` on pointed monoids is invariant and decidable on finite pointed monoids,
`L` is a constructively given regular language and its syntactic morphism `σ_L` is non-erasing,
then it is decidable whether `P` holds on `(X*, L)`. Their proof computes the syntactic monoid of
`L` and decides `P` there.

Here `L` is given by a finite DFA `D`, and `P` is decided on the transition monoid
`D.TransMonoid`, pointed by the transitions that take the initial state to an accepting state.
The word-evaluation morphism `X* → D.TransMonoid` is surjective, its kernel refines the syntactic
congruence of `D.accepts`, and it is non-erasing whenever `σ_L` is; invariance of `P` therefore
transfers `P` along it in both directions. For a reachable reduced DFA such as `D.minimize`, the
transition monoid is the syntactic monoid
(`Cslib.ForMathlib.DFA.transMonoidEquivSyntacticMonoid`), but any finite DFA works.

The non-erasing hypothesis on `σ_L` is itself decidable: a nonempty word maps to `1` iff some
letter followed by some element of the transition monoid of `D.minimize` does.

## Main results

* `Cslib.Language.PointedPredicate.IsInvariant.iff_transMonoid`: for an invariant `P` and a
  non-erasing `σ_L`, `P` holds on `(X*, D.accepts)` iff it holds on the pointed transition monoid
  of `D`.
* `Cslib.Language.PointedPredicate.IsInvariant.decidableAccepts` (Proposition 8.1(2)): the
  resulting computable decision procedure.
* `Cslib.Language.homSyntacticMonoid_accepts_nonErasing_iff`,
  `Cslib.Language.instDecidableHomSyntacticMonoidAcceptsNonErasing`: the non-erasing hypothesis
  is decidable.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open FreeMonoid Cslib.ForMathlib.DFA

variable {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq Q]

/-- The step of the proof of [JurgensenKonstantinidis1997, Proposition 8.1(2)]: if the syntactic
morphism of `D.accepts` is non-erasing, an invariant predicate holds on `(X*, D.accepts)` iff it
holds on the transition monoid of `D` pointed by the transitions taking `D.start` to an accepting
state. -/
theorem PointedPredicate.IsInvariant.iff_transMonoid {P : PointedPredicate}
    (hP : P.IsInvariant) (D : DFA α Q)
    (hne : ∀ w, D.accepts.homSyntacticMonoid w = 1 → w = 1) :
    P (FreeMonoid α) (toList ⁻¹' D.accepts) ↔
      P D.TransMonoid {t | t.val D.start ∈ D.accept} := by
  have hs := wordToTransHom_surjective D
  have hφ : ∀ w, wordToTransHom D w = 1 → w = 1 := fun w hw => hne w <| by
    have hq : ∀ q, D.evalFrom q w.toList = q := fun q => congrFun (congrArg Subtype.val hw) q
    rw [← map_one D.accepts.homSyntacticMonoid, ← ofList_toList w, ← ofList_nil,
      _root_.Language.homSyntacticMonoid_iff_myhillCongruence]
    intro x y
    simp only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append, hq,
      List.append_nil]
  have hpre : wordToTransHom D ⁻¹' {t | t.val D.start ∈ D.accept} = toList ⁻¹' D.accepts := rfl
  rw [← hpre]
  exact ⟨hP.1 _ _ _ hs _, hP.2 _ _ _ hs hφ _⟩

/-- **[JurgensenKonstantinidis1997, Proposition 8.1(2)]**: if `P` is invariant and decidable on
finite pointed monoids (`decP`, for monoids given by a `Fintype` with decidable equality and a
decidable subset) and the syntactic morphism of `D.accepts` is non-erasing, then it is decidable
whether `P` holds on `(X*, D.accepts)`. The procedure decides `P` on the transition monoid of
`D` (`PointedPredicate.IsInvariant.iff_transMonoid`). -/
@[expose] def PointedPredicate.IsInvariant.decidableAccepts {P : PointedPredicate}
    (hP : P.IsInvariant)
    (decP : ∀ (N : Type) [Monoid N] [Fintype N] [DecidableEq N] (A : Set N)
      [DecidablePred (· ∈ A)], Decidable (P N A))
    (D : DFA α Q) [DecidablePred (· ∈ D.accept)]
    (hne : ∀ w, D.accepts.homSyntacticMonoid w = 1 → w = 1) :
    Decidable (P (FreeMonoid α) (toList ⁻¹' D.accepts)) :=
  haveI : DecidablePred (· ∈ {t : D.TransMonoid | t.val D.start ∈ D.accept}) := fun t =>
    inferInstanceAs (Decidable (t.val D.start ∈ D.accept))
  decidable_of_iff _ (hP.iff_transMonoid D hne).symm

/-- The syntactic morphism of `D.accepts` is non-erasing iff no letter followed by an element of
the transition monoid of the minimal DFA `D.minimize` gives `1`. -/
theorem homSyntacticMonoid_accepts_nonErasing_iff (D : DFA α Q) [DecidablePred (· ∈ D.accept)] :
    (∀ w, D.accepts.homSyntacticMonoid w = 1 → w = 1) ↔
      ∀ (a : α) (t : D.minimize.TransMonoid), D.minimize.wordToTrans [a] * t ≠ 1 := by
  have he := transMonoidEquivSyntacticMonoid_wordToTrans D.minimize D.isReachable_minimize
    D.isReduced_minimize
  rw [← D.accepts_minimize]
  refine ⟨fun h a t ht => ?_, fun h w hw => ?_⟩
  · obtain ⟨v, rfl⟩ := D.minimize.wordToTrans_surjective t
    rw [← DFA.wordToTrans_append] at ht
    have := h (ofList ([a] ++ v)) (by rw [← he, ht, map_one])
    simp at this
  · rw [← ofList_toList w] at hw ⊢
    cases hl : w.toList with
    | nil => rfl
    | cons a v =>
      refine (h a (D.minimize.wordToTrans v) ?_).elim
      apply (transMonoidEquivSyntacticMonoid D.minimize D.isReachable_minimize
        D.isReduced_minimize).injective
      rw [← DFA.wordToTrans_append, he, map_one, ← hw, hl]
      rfl

/-- The non-erasing hypothesis of `PointedPredicate.IsInvariant.decidableAccepts` is decidable. -/
instance instDecidableHomSyntacticMonoidAcceptsNonErasing (D : DFA α Q)
    [DecidablePred (· ∈ D.accept)] :
    Decidable (∀ w, D.accepts.homSyntacticMonoid w = 1 → w = 1) :=
  decidable_of_iff _ (homSyntacticMonoid_accepts_nonErasing_iff D).symm

end Cslib.Language
