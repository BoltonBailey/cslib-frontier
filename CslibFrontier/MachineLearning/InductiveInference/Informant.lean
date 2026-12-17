/-
Copyright (c) 2026 Matthew Doty, Alexandre Rademaker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Alexandre Rademaker
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.OmegaSequence.Init
public import Mathlib.Data.Set.Countable
public import Mathlib.Order.Filter.AtTopBot.Basic
import CslibFrontier.MachineLearning.InductiveInference.Basic

/-!
# Identification in the limit from informant

An *informant* for a language `L ⊆ α` presents every string of `α`, each with its membership bit
for `L`; unlike a text it supplies negative data. Gold [Gold1967] contrasted the two: from
informant, every countable class of languages is identifiable, by *identification by
enumeration*: conjecture the first language in an enumeration of the class that agrees with all
data so far. Each wrong language earlier in the enumeration differs from the target at some
string, which the informant eventually presents with its bit, and the target itself never
disagrees. Together with Gold's theorem for texts
(`Cslib.MachineLearning.InductiveInference.not_identifiable_of_finite_subsets`) this shows that
the obstruction to learning from text is the lack of negative data, not the size of the class.

## Main definitions

* `Cslib.MachineLearning.InductiveInference.Informant`,
  `Cslib.MachineLearning.InductiveInference.Informant.IsFor`: an ω-sequence of strings with
  membership bits, and the condition that it is a complete and correct presentation of `L`.
* `Cslib.MachineLearning.InductiveInference.InformantLearner`: a map from finite sequences of
  labelled strings to conjectured languages.
* `Cslib.MachineLearning.InductiveInference.IdentifiesFromInformant`,
  `Cslib.MachineLearning.InductiveInference.IdentifiableFromInformant`: identification in the
  limit from informant, of one language and of a class.

## Main results

* `Cslib.MachineLearning.InductiveInference.identifiableFromInformant_of_countable`: every
  countable class of languages is identifiable from informant.

## Implementation notes

As for texts, learners are arbitrary functions conjecturing languages (the ineffective model).
Gold's informants present the words over a finite alphabet with their bits [Gold1967, §2]; here
the strings form a nonempty countable type. These assumptions ensure that every target has
an informant, including the empty language.

`identifiableFromInformant_of_countable` is proved by viewing an informant for `L` as a pause-free
text for the graph `{(x, b) | b = true ↔ x ∈ L}` over `α × Bool`. Distinct graphs are incomparable,
so every graph has the empty telltale and
`Cslib.MachineLearning.InductiveInference.identifiable_of_isTelltale` yields the
identification-by-enumeration learner.

## References

* [Gold1967]
-/

public section

open Filter Set Cslib

namespace Cslib.MachineLearning.InductiveInference

variable {α : Type*}

/-- An **informant** presents strings together with membership bits. -/
abbrev Informant (α : Type*) := ωSequence (α × Bool)

/-- `i` is an informant **for** `L`: every string is presented, and each with its correct
membership bit for `L`. -/
@[expose] def Informant.IsFor (i : Informant α) (L : Set α) : Prop :=
  (∀ x, ∃ n, (i n).fst = x) ∧ ∀ n, ((i n).snd = true ↔ (i n).fst ∈ L)

/-- Enumerate every string and report its membership bit. -/
theorem Informant.exists_isFor [Nonempty α] [Countable α] (L : Set α) :
    ∃ i : Informant α, i.IsFor L := by
  classical
  obtain ⟨f, hf⟩ := exists_surjective_nat α
  refine ⟨⟨fun n => (f n, decide (f n ∈ L))⟩, ?_, ?_⟩
  · intro x
    obtain ⟨n, hn⟩ := hf x
    exact ⟨n, by simp [ωSequence.get_fun, hn]⟩
  · intro n
    simp [ωSequence.get_fun]

/-- A learner from informant conjectures a language from each finite sequence of labelled
strings. -/
abbrev InformantLearner (α : Type*) := List (α × Bool) → Set α

/-- `φ` **identifies** `L` **in the limit from informant** when on every informant for `L` its
conjectures are eventually `L`, and at least one such informant exists. -/
@[expose] def IdentifiesFromInformant (φ : InformantLearner α) (L : Set α) : Prop :=
  (∃ i : Informant α, i.IsFor L) ∧ ∀ i : Informant α, i.IsFor L → ∀ᶠ n in atTop, φ (i.take n) = L

/-- A class of languages is **identifiable in the limit from informant** when one learner
identifies each of its languages from informant. -/
@[expose] def IdentifiableFromInformant (𝓛 : Set (Set α)) : Prop :=
  ∃ φ : InformantLearner α, ∀ L ∈ 𝓛, IdentifiesFromInformant φ L

/-- Every countable class of languages is identifiable in the limit from informant
[Gold1967, §8, "Language identifiability", p. 460], by identification by enumeration: conjecture
the first language of an enumeration of the class that agrees with every labelled string
presented so far. Gold: "If information presentation is by informant, then [...] any countable
class of languages is ineffectively identifiable in the limit using identification by
enumeration."

Deviations from the source: learners conjecture languages rather than names (§2, pp. 450–451),
and strings form a nonempty countable type rather than the words over a finite alphabet.
The informant is Gold's arbitrary informant (§2, p. 450), which presents every string with a bit at
least once. -/
theorem identifiableFromInformant_of_countable [Nonempty α] [Countable α]
    {𝓛 : Set (Set α)} (hc : 𝓛.Countable) :
    IdentifiableFromInformant 𝓛 := by
  let graph (L : Set α) : Set (α × Bool) := {p | p.snd = true ↔ p.fst ∈ L}
  have hgraph_sub {L₁ L₂ : Set α} (h : graph L₁ ⊆ graph L₂) : L₁ = L₂ := Set.ext fun x ↦
    ⟨fun hx ↦ (h (show (x, true) ∈ graph L₁ from iff_of_true rfl hx)).mp rfl,
     fun hx ↦ by_contra fun hnx ↦
       Bool.false_ne_true
         ((h (show (x, false) ∈ graph L₁ from iff_of_false Bool.false_ne_true hnx)).mpr hx)⟩
  obtain ⟨φ, hφ⟩ := identifiable_of_isTelltale (hc.image graph) (by
    rintro _ ⟨L, _, rfl⟩
    refine ⟨∅, finite_empty, empty_subset _, ?_⟩
    rintro _ ⟨L', _, rfl⟩ _ hss
    exact hss.ne (congrArg graph (hgraph_sub hss.subset)))
  refine ⟨fun σ ↦ {x | (x, true) ∈ φ (σ.map some)}, fun L hL ↦
    ⟨Informant.exists_isFor L, fun i ⟨hall, hbit⟩ ↦ ?_⟩⟩
  have ht : Text.content (i.map some) = graph L := Set.ext fun ⟨x, b⟩ ↦ by
    simp only [Text.mem_content, ωSequence.get_map, Option.some.injEq, graph, mem_ofPred_eq]
    refine ⟨fun ⟨n, hn⟩ ↦ by simpa [hn] using hbit n, fun hb ↦ ?_⟩
    obtain ⟨n, hn⟩ := hall x
    exact ⟨n, Prod.ext hn (Bool.eq_iff_iff.mpr ((hbit n).trans (hn ▸ hb.symm)))⟩
  filter_upwards [hφ (graph L) ⟨L, hL, rfl⟩ (i.map some) ht] with n hn
  rw [← ωSequence.map_take] at hn
  ext x
  simp [hn, graph]

end Cslib.MachineLearning.InductiveInference
