/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.RegularSyntacticMonoid
import CslibFrontier.Computability.Languages.SyntacticMonoid

/-!
# Deciding independence of regular languages through invariant predicates

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, Theorem 9.2, p. 577] state: let `D` be
a dependence system such that
1. there is (effectively) an invariant predicate `P_D` on pointed monoids with `L ∈ 𝓛_D` iff
   `P_D` is true on `(X*, L)`, and
2. for every `L ∈ 𝓛_D` the syntactic morphism `σ_L` is non-erasing;

then for any constructively given regular language `L ⊆ X⁺` it is decidable whether `L` is
`D`-independent. The source derives it (p. 578) from Proposition 8.1 (pp. 568–569), which is
`PointedPredicate.IsInvariant.decidableAccepts` in `RegularSyntacticMonoid.lean`.

Here `L` is given by a finite DFA `M` with `[] ∉ M.accepts`, and "effectively" means that `P` is
decidable on finite pointed monoids, as in `decidableAccepts`. The procedure: if `M` accepts
nothing, the answer is `P` on `(X*, ∅)`, which is decided on the transition monoid of a two-state
automaton whose word-evaluation morphism is non-erasing; otherwise, if `σ_L` erases a word,
`L` is dependent by hypothesis 2, and if it does not, Proposition 8.1(2) applies.

Hypothesis 2 is assumed only for nonempty `L`. As printed it can never hold over a nonempty
alphabet: the empty language is `D`-independent and its syntactic monoid is trivial, so `σ_∅`
erases every word. The hypothesis for nonempty languages is implied by the printed one, so the
Lean statement implies the printed theorem, and it holds for the classes named on p. 578 (all of
them are prefix codes or suffix codes; `homSyntacticMonoid_nonErasing_of_isPrefixFree`,
`homSyntacticMonoid_nonErasing_of_isSuffixFree`). `D` may be any family of languages; the
procedure does not use that it is a dependence system.

## Main results

* `Cslib.Language.PointedPredicate.IsInvariant.notMem_accepts_iff` (Theorem 9.2): under the two
  hypotheses, `M.accepts ∉ D` iff either `M.accepts` is empty and `P` holds on `(X*, ∅)`, or
  `σ_L` is non-erasing and `P` holds on the pointed transition monoid of `M`.
* `Cslib.Language.PointedPredicate.IsInvariant.decidableNotMemAccepts` (Theorem 9.2): the
  resulting computable decision procedure.
* `Cslib.Language.homSyntacticMonoid_nonErasing_of_isPrefixFree`,
  `Cslib.Language.homSyntacticMonoid_nonErasing_of_isSuffixFree`: hypothesis 2 for nonempty
  prefix codes and suffix codes.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open FreeMonoid InformationTheory Cslib.ForMathlib.DFA

variable {α Q : Type}

/-- The syntactic morphism of a nonempty prefix code is non-erasing: if `σ_L(w) = 1` and `u ∈ L`
then `u w ∈ L`, so `w` is empty. -/
theorem homSyntacticMonoid_nonErasing_of_isPrefixFree {L : Language α} (hL : IsPrefixFree L)
    (hne : ∃ u, u ∈ L) : ∀ w, L.homSyntacticMonoid w = 1 → w = 1 := by
  obtain ⟨u, hu⟩ := hne
  intro w hw
  rw [← map_one L.homSyntacticMonoid, ← ofList_toList w, ← ofList_nil,
    _root_.Language.homSyntacticMonoid_iff_myhillCongruence] at hw
  have huw : u ++ w.toList ∈ L := by simpa using (hw u []).mpr (by simpa using hu)
  rw [← ofList_toList w, List.self_eq_append_right.mp (hL u hu _ huw (List.prefix_append _ _))]
  rfl

/-- The syntactic morphism of a nonempty suffix code is non-erasing. -/
theorem homSyntacticMonoid_nonErasing_of_isSuffixFree {L : Language α} (hL : IsSuffixFree L)
    (hne : ∃ u, u ∈ L) : ∀ w, L.homSyntacticMonoid w = 1 → w = 1 := by
  obtain ⟨u, hu⟩ := hne
  intro w hw
  rw [← map_one L.homSyntacticMonoid, ← ofList_toList w, ← ofList_nil,
    _root_.Language.homSyntacticMonoid_iff_myhillCongruence] at hw
  have hwu : w.toList ++ u ∈ L := by simpa using (hw [] u).mpr (by simpa using hu)
  rw [← ofList_toList w, List.self_eq_append_left.mp (hL u hu _ hwu (List.suffix_append _ _))]
  rfl

variable [Fintype α] [Fintype Q] [DecidableEq Q]

/-- A two-state DFA accepting nothing whose word-evaluation morphism is non-erasing: every letter
moves to the state `true`, which is never left. -/
@[expose] def emptyNonErasingDFA (α : Type) : DFA α Bool :=
  ⟨fun _ _ => true, false, ∅⟩

/-- `P` holds on `(X*, ∅)` iff it holds on `(N, ∅)` for the transition monoid `N` of
`emptyNonErasingDFA`. -/
theorem PointedPredicate.IsInvariant.empty_iff_transMonoid {P : PointedPredicate}
    (hP : P.IsInvariant) :
    P (FreeMonoid α) ∅ ↔ P (emptyNonErasingDFA α).TransMonoid ∅ := by
  have hs := wordToTransHom_surjective (emptyNonErasingDFA α)
  have hφ : ∀ w, wordToTransHom (emptyNonErasingDFA α) w = 1 → w = 1 := by
    intro w hw
    rw [← ofList_toList w] at hw ⊢
    cases hl : w.toList with
    | nil => rfl
    | cons a v =>
      have h := congrFun (congrArg Subtype.val hw) false
      rw [hl] at h
      change List.foldl (fun _ _ => true) true v = false at h
      rw [List.foldl_fixed' (fun _ => rfl)] at h
      exact absurd h Bool.noConfusion
  have hpre : wordToTransHom (emptyNonErasingDFA α) ⁻¹' ∅ = ∅ := Set.preimage_empty
  exact ⟨fun h => hP.1 _ _ _ hs ∅ (hpre ▸ h), fun h => hpre ▸ hP.2 _ _ _ hs hφ ∅ h⟩

/-- **[JurgensenKonstantinidis1997, Theorem 9.2]**, the reduction: let `P` be an invariant
predicate that defines `D`-independence on languages of nonempty words (`hPD`), and let the
syntactic morphism of every nonempty `D`-independent language of nonempty words be non-erasing
(`hne`). For a DFA `M` accepting only nonempty words, `M.accepts` is `D`-independent iff either
`M.accepts` is empty and `P` holds on `(X*, ∅)`, or the syntactic morphism of `M.accepts` is
non-erasing and `P` holds on the transition monoid of `M` pointed by the transitions taking
`M.start` to an accepting state. -/
theorem PointedPredicate.IsInvariant.notMem_accepts_iff {D : Set (Language α)}
    {P : PointedPredicate} (hP : P.IsInvariant)
    (hPD : ∀ L : Language α, [] ∉ L → (L ∉ D ↔ P (FreeMonoid α) (toList ⁻¹' L)))
    (hne : ∀ L : Language α, [] ∉ L → (∃ u, u ∈ L) → L ∉ D →
      ∀ w, L.homSyntacticMonoid w = 1 → w = 1)
    (M : DFA α Q) (h0 : [] ∉ M.accepts) :
    M.accepts ∉ D ↔
      ((¬∃ w, w ∈ M.accepts) ∧ P (FreeMonoid α) ∅) ∨
        ((∀ w, M.accepts.homSyntacticMonoid w = 1 → w = 1) ∧
          P M.TransMonoid {t | t.val M.start ∈ M.accept}) := by
  rw [hPD _ h0]
  by_cases hE : ∃ w, w ∈ M.accepts
  · by_cases hN : ∀ w, M.accepts.homSyntacticMonoid w = 1 → w = 1
    · simp only [hE, not_true_eq_false, false_and, false_or]
      exact (hP.iff_transMonoid M hN).trans (and_iff_right hN).symm
    · simp only [hE, hN, not_true_eq_false, false_and, or_self, iff_false]
      exact fun h => hN (hne _ h0 hE ((hPD _ h0).mpr h))
  · have hM : toList ⁻¹' M.accepts = ∅ :=
      Set.eq_empty_of_forall_notMem fun w hw => hE ⟨_, hw⟩
    rw [hM]
    refine ⟨fun h => .inl ⟨hE, h⟩, ?_⟩
    rintro (⟨-, h⟩ | ⟨hN, h⟩)
    · exact h
    · rw [← hM]
      exact (hP.iff_transMonoid M hN).mpr h

/-- **[JurgensenKonstantinidis1997, Theorem 9.2]**: if `P` is an invariant predicate, decidable on
finite pointed monoids (`decP`), that defines `D`-independence on languages of nonempty words
(`hPD`), and the syntactic morphism of every nonempty `D`-independent language of nonempty words
is non-erasing (`hne`), then it is decidable whether the language of a DFA `M` accepting only
nonempty words is `D`-independent. Correctness is
`PointedPredicate.IsInvariant.notMem_accepts_iff`. -/
@[expose] def PointedPredicate.IsInvariant.decidableNotMemAccepts {D : Set (Language α)}
    {P : PointedPredicate} (hP : P.IsInvariant)
    (decP : ∀ (N : Type) [Monoid N] [Fintype N] [DecidableEq N] (A : Set N)
      [DecidablePred (· ∈ A)], Decidable (P N A))
    (hPD : ∀ L : Language α, [] ∉ L → (L ∉ D ↔ P (FreeMonoid α) (toList ⁻¹' L)))
    (hne : ∀ L : Language α, [] ∉ L → (∃ u, u ∈ L) → L ∉ D →
      ∀ w, L.homSyntacticMonoid w = 1 → w = 1)
    (M : DFA α Q) [DecidablePred (· ∈ M.accept)] (h0 : [] ∉ M.accepts) :
    Decidable (M.accepts ∉ D) :=
  haveI : DecidablePred (· ∈ {t : M.TransMonoid | t.val M.start ∈ M.accept}) := fun t =>
    inferInstanceAs (Decidable (t.val M.start ∈ M.accept))
  haveI := decP M.TransMonoid {t | t.val M.start ∈ M.accept}
  haveI := decP (emptyNonErasingDFA α).TransMonoid ∅
  haveI : Decidable (P (FreeMonoid α) ∅) :=
    decidable_of_iff _ hP.empty_iff_transMonoid.symm
  decidable_of_iff _ (hP.notMem_accepts_iff hPD hne M h0).symm

end Cslib.Language
