/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Order.Concept

public import CslibFrontier.Computability.Languages.ContextualGrammar

/-!
# The string–context Galois connection and the Sestier closure

Fix a language `L` over `α`. A *context* is a pair `(u, v)` of words; it *accepts* a string `x`
in `L` when `u ++ x ++ v ∈ L`. Following [Marcus, pp. 218–222][Marcus1997], every set of strings
`X` determines the set `contexts L X` of contexts accepting all of `X`. Dually, every set of
contexts `Y` determines the set `strings L Y` of strings accepted by all of `Y`. These two
antitone maps form a Galois connection. Their composite `X ↦ strings L (contexts L X)` is the
*Sestier closure* of `X` with respect to `L`, and it is a closure operator (Ore's theorem).

We also formalize the linguistic categories that Marcus compares with the Sestier closure:

* Dobrushin's *domination*: `x` dominates `y` when every context accepting `x` also accepts `y`.
* Marcus's *grammatical category* `G(X)`: `X` together with the strings dominated by some string
  of `X`.
* Kunze's *category* `K(X)`: `X` together with every set `Y` such that each context accepting
  all of `X` also accepts all of `Y`.
* Dobrushin's *distributional class* of `x`: the strings accepted by exactly the same contexts as
  `x`.

## Main definitions

* `Cslib.Language.contexts`, `Cslib.Language.strings`: the two halves of the Galois connection,
  Mathlib's `upperPolar` and `lowerPolar` for the relation "`c` accepts `x` in `L`".
* `Cslib.Language.sestierClosure`: the Sestier closure, Mathlib's `extentClosure` for the same
  relation.
* `Cslib.Language.Dominates`, `Cslib.Language.grammaticalCategory`,
  `Cslib.Language.kunzeCategory`, `Cslib.Language.distributionalClass`.

## Main results

* `Cslib.Language.galoisConnection_contexts_strings`: strings and contexts are related by a
  Galois connection (with the inclusion order on both sides and the antitone maps written
  through `OrderDual`).
* `Cslib.Language.isClosed_sestierClosure_iff`: `X` is a Sestier closure iff `φ(X) = X`. The
  Sestier closure is extensive, monotone and idempotent by the generic
  `ClosureOperator.le_closure`, `ClosureOperator.monotone` and `ClosureOperator.idempotent`.
* `Cslib.Language.kunzeCategory_eq_sestierClosure`: `K(X) = φ(X)`.
* `Cslib.Language.grammaticalCategory_subset_sestierClosure`: `G(X) ⊆ K(X)`.
* `Cslib.Language.grammaticalCategory_distributionalClass`: `G(X) = K(X)` when `X` is a
  distributional class.
* `Cslib.Language.grammaticalCategory_idem`, `Cslib.Language.exists_eq_grammaticalCategory_iff`:
  `G(G(X)) = G(X)`, so `X` is a grammatical category iff `G(X) = X`.
* `Cslib.Language.grammaticalCategory_sestierClosure`: every Sestier closure is a grammatical
  category.
* `Cslib.Language.exists_grammaticalCategory_not_closed`: the converse fails.

## References

* [S. Marcus, *Contextual Grammars and Natural Languages*][Marcus1997]
-/

public section

namespace Cslib.Language

variable {α : Type*}

/-- The contexts accepting in `L` every string of `X` (Sestier's operator `c(L, X)`): the upper
polar of `X` for the relation "`c` accepts `x` in `L`". -/
abbrev contexts (L : Language α) : Set (List α) → Set (WordContext α) :=
  upperPolar fun x c => c.adjoin x ∈ L

/-- The strings accepted in `L` by every context of `Y` (Sestier's operator `s(L, Y)`): the lower
polar of `Y` for the relation "`c` accepts `x` in `L`". -/
abbrev strings (L : Language α) : Set (WordContext α) → Set (List α) :=
  lowerPolar fun x c => c.adjoin x ∈ L

variable {L : Language α}

/-- Membership in `c(L, X)`. -/
@[simp]
theorem mem_contexts {X : Set (List α)} {c : WordContext α} :
    c ∈ contexts L X ↔ ∀ x ∈ X, c.adjoin x ∈ L := Iff.rfl

/-- Membership in `s(L, Y)`. -/
@[simp]
theorem mem_strings {Y : Set (WordContext α)} {x : List α} :
    x ∈ strings L Y ↔ ∀ c ∈ Y, c.adjoin x ∈ L := Iff.rfl

/-- **Galois connection between strings and contexts** [Marcus1997, p. 218]: the antitone maps
`contexts L` and `strings L` form a Galois connection, written with `OrderDual` on contexts. This
is Mathlib's `gc_upperPolar_lowerPolar` for the acceptance relation. -/
theorem galoisConnection_contexts_strings (L : Language α) :
    GaloisConnection (OrderDual.toDual ∘ contexts L) (strings L ∘ OrderDual.ofDual) :=
  gc_upperPolar_lowerPolar _

/-- The **Sestier closure** `φ(X) = s(L, c(L, X))` as a closure operator on sets of strings: the
`extentClosure` of the acceptance relation. Its extensivity, monotonicity and idempotence are the
generic `ClosureOperator.le_closure`, `ClosureOperator.monotone` and
`ClosureOperator.idempotent`. -/
def sestierClosure (L : Language α) : ClosureOperator (Set (List α)) :=
  extentClosure fun x (c : WordContext α) => c.adjoin x ∈ L

/-- Unfolding the Sestier closure: `φ(X) = s(L, c(L, X))`. -/
theorem sestierClosure_apply (X : Set (List α)) :
    sestierClosure L X = strings L (contexts L X) := by
  rfl

theorem mem_sestierClosure_iff {X : Set (List α)} {y : List α} :
    y ∈ sestierClosure L X ↔ contexts L X ⊆ contexts L {y} := by
  simp [sestierClosure_apply, Set.subset_def]

/-- A closed set has the same accepting contexts as its generators: `c(φ(X)) = c(X)`. -/
theorem contexts_sestierClosure (X : Set (List α)) :
    contexts L (sestierClosure L X) = contexts L X :=
  upperPolar_lowerPolar_upperPolar _ X

/-- `X` is a Sestier closure of some set iff it is closed (`φ(X) = X`) [Marcus1997, p. 222]. This
is Mathlib's `ClosureOperator.setOfPred_isClosed_eq_range_closure` with
`ClosureOperator.isClosed_iff`. -/
theorem isClosed_sestierClosure_iff {X : Set (List α)} :
    (∃ U, X = sestierClosure L U) ↔ sestierClosure L X = X :=
  (exists_congr fun _ => eq_comm).trans <|
    (Set.ext_iff.mp (sestierClosure L).setOfPred_isClosed_eq_range_closure X).symm.trans
      (sestierClosure L).isClosed_iff

/-! ### Domination, grammatical categories, and Kunze categories -/

/-- Dobrushin's domination: `x` dominates `y` in `L` if every context accepting `x` in `L` also
accepts `y` in `L`. -/
@[expose] def Dominates (L : Language α) (x y : List α) : Prop :=
  ∀ c : WordContext α, c.adjoin x ∈ L → c.adjoin y ∈ L

theorem dominates_iff_contexts_subset {x y : List α} :
    Dominates L x y ↔ contexts L {x} ⊆ contexts L {y} := by
  simp only [Set.subset_def, mem_contexts, Set.mem_singleton_iff, forall_eq]
  rfl

theorem Dominates.refl (x : List α) : Dominates L x x := fun _ h => h

theorem Dominates.trans {x y z : List α} (hxy : Dominates L x y) (hyz : Dominates L y z) :
    Dominates L x z :=
  fun c h => hyz c (hxy c h)

/-- Marcus's grammatical category `G(X)`: `X` together with all strings dominated by some string
of `X`. -/
@[expose] def grammaticalCategory (L : Language α) (X : Set (List α)) : Set (List α) :=
  X ∪ {y | ∃ x ∈ X, Dominates L x y}

/-- Kunze's category `K(X)`: `X` together with every set `Y` of strings such that every context
accepting all strings of `X` also accepts all strings of `Y`. -/
@[expose] def kunzeCategory (L : Language α) (X : Set (List α)) : Set (List α) :=
  X ∪ ⋃₀ {Y | contexts L X ⊆ contexts L Y}

/-- The distributional class of `x`: strings accepted by exactly the same contexts as `x`. -/
@[expose] def distributionalClass (L : Language α) (x : List α) : Set (List α) :=
  {y | contexts L {y} = contexts L {x}}

theorem grammaticalCategory_eq (X : Set (List α)) :
    grammaticalCategory L X = {y | ∃ x ∈ X, Dominates L x y} := by
  ext y
  simp only [grammaticalCategory, Set.mem_union, Set.mem_ofPred_eq]
  exact ⟨fun h => h.elim (fun hy => ⟨y, hy, .refl y⟩) id, Or.inr⟩

/-- **Kunze categories are Sestier closures** [Marcus1997, p. 221]: `K(X) = φ(X)`. -/
theorem kunzeCategory_eq_sestierClosure (X : Set (List α)) :
    kunzeCategory L X = sestierClosure L X := by
  ext y
  simp only [kunzeCategory, Set.mem_union, Set.mem_sUnion, Set.mem_ofPred_eq]
  constructor
  · rintro (hy | ⟨Y, hY, hy⟩)
    · exact (sestierClosure L).le_closure X hy
    · exact lowerPolar_anti _ hY (subset_lowerPolar_upperPolar _ Y hy)
  · exact fun hy => Or.inr ⟨{y}, mem_sestierClosure_iff.mp hy, rfl⟩

/-- **The grammatical category is contained in the Kunze category** [Marcus1997, p. 221]:
`G(X) ⊆ K(X) = φ(X)`. -/
theorem grammaticalCategory_subset_sestierClosure (X : Set (List α)) :
    grammaticalCategory L X ⊆ sestierClosure L X := by
  rw [grammaticalCategory_eq]
  rintro y ⟨x, hx, hxy⟩
  refine mem_sestierClosure_iff.mpr ?_
  exact (upperPolar_anti _ (Set.singleton_subset_iff.mpr hx)).trans
    (dominates_iff_contexts_subset.mp hxy)

theorem subset_grammaticalCategory (X : Set (List α)) : X ⊆ grammaticalCategory L X :=
  Set.subset_union_left

/-- `G(G(X)) = G(X)` [Marcus1997, p. 221]. -/
theorem grammaticalCategory_idem (X : Set (List α)) :
    grammaticalCategory L (grammaticalCategory L X) = grammaticalCategory L X := by
  refine (Set.Subset.antisymm ?_ (subset_grammaticalCategory _))
  rw [grammaticalCategory_eq, grammaticalCategory_eq]
  rintro z ⟨y, ⟨x, hx, hxy⟩, hyz⟩
  exact ⟨x, hx, hxy.trans hyz⟩

/-- `X` is a grammatical category of some set iff `G(X) = X` [Marcus1997, p. 221]. -/
theorem exists_eq_grammaticalCategory_iff {X : Set (List α)} :
    (∃ U, X = grammaticalCategory L U) ↔ grammaticalCategory L X = X := by
  refine ⟨?_, fun h => ⟨X, h.symm⟩⟩
  rintro ⟨U, rfl⟩
  exact grammaticalCategory_idem U

/-- **Every Sestier closure is a grammatical category** [Marcus1997, p. 221]:
`G(φ(X)) = φ(X)`. -/
theorem grammaticalCategory_sestierClosure (X : Set (List α)) :
    grammaticalCategory L (sestierClosure L X) = sestierClosure L X :=
  Set.Subset.antisymm
    ((grammaticalCategory_subset_sestierClosure _).trans ((sestierClosure L).idempotent X).le)
    (subset_grammaticalCategory _)

/-- **On distributional classes, grammatical and Kunze categories agree** [Marcus1997,
p. 221]. -/
theorem grammaticalCategory_distributionalClass (x : List α) :
    grammaticalCategory L (distributionalClass L x) =
      kunzeCategory L (distributionalClass L x) := by
  rw [kunzeCategory_eq_sestierClosure]
  refine Set.Subset.antisymm (grammaticalCategory_subset_sestierClosure _) ?_
  intro y hy
  have hx : x ∈ distributionalClass L x := rfl
  rw [grammaticalCategory_eq]
  refine ⟨x, hx, dominates_iff_contexts_subset.mpr ?_⟩
  refine subset_trans (fun c hc => ?_) (mem_sestierClosure_iff.mp hy)
  intro z hz
  have hzc : c ∈ contexts L {z} := by rw [hz]; exact hc
  exact hzc rfl

/-! ### A grammatical category that is not closed -/

private def exampleLanguage : Language Char :=
  {['a', 'p'], ['a', 'q'], ['b', 'q'], ['b', 'r'], ['z', 'q']}

private theorem mem_exampleLanguage_iff {w : List Char} :
    w ∈ exampleLanguage ↔ w = ['a', 'p'] ∨ w = ['a', 'q'] ∨ w = ['b', 'q'] ∨ w = ['b', 'r'] ∨
      w = ['z', 'q'] := Iff.rfl

private theorem eq_of_append_singleton_mem {y : List Char} {c : Char}
    (h : y ++ [c] ∈ exampleLanguage) :
    ∃ d, y = [d] := by
  rcases y with _ | ⟨d, _ | ⟨d', y⟩⟩
  · rw [mem_exampleLanguage_iff] at h
    simp only [List.nil_append, List.cons.injEq, reduceCtorEq, and_false, or_self] at h
  · exact ⟨d, rfl⟩
  · rw [mem_exampleLanguage_iff] at h
    simp only [List.cons_append, List.cons.injEq, List.append_eq_nil_iff, reduceCtorEq,
      and_false, or_self] at h

/-- **Not every grammatical category is closed** [Marcus1997, p. 221]: in the language
`{ap, aq, bq, br, zq}`, the set `{a, b}` is a grammatical category (no other string is dominated
by `a` or `b`), but its Sestier closure also contains `z`, which is accepted by the only context
`(ε, q)` shared by `a` and `b`. -/
theorem exists_grammaticalCategory_not_closed :
    ∃ (L : Language Char) (X : Set (List Char)),
      grammaticalCategory L X = X ∧ sestierClosure L X ≠ X := by
  refine ⟨exampleLanguage, {['a'], ['b']}, ?_, ?_⟩
  · refine Set.Subset.antisymm ?_ (subset_grammaticalCategory _)
    rw [grammaticalCategory_eq]
    rintro y ⟨x, hx, hxy⟩
    rcases hx with rfl | rfl
    · have h₁ := hxy ⟨[], ['p']⟩ (by simp [WordContext.adjoin, mem_exampleLanguage_iff])
      obtain ⟨d, rfl⟩ := eq_of_append_singleton_mem (by simpa [WordContext.adjoin] using h₁)
      simp only [WordContext.adjoin, List.nil_append, ↓Char.isValue, List.cons_append,
        mem_exampleLanguage_iff, List.cons.injEq, and_true, Char.reduceEq, and_false, or_self,
        or_false] at h₁
      simp [h₁]
    · have h₁ := hxy ⟨[], ['r']⟩ (by simp [WordContext.adjoin, mem_exampleLanguage_iff])
      obtain ⟨d, rfl⟩ := eq_of_append_singleton_mem (by simpa [WordContext.adjoin] using h₁)
      simp only [WordContext.adjoin, List.nil_append, ↓Char.isValue, List.cons_append,
        mem_exampleLanguage_iff, List.cons.injEq, Char.reduceEq, and_true, and_false, or_false,
        false_or] at h₁
      simp [h₁]
  · intro h
    have hz : ['z'] ∈ sestierClosure exampleLanguage {['a'], ['b']} := by
      rw [mem_sestierClosure_iff]
      rintro ⟨u, v⟩ hc z rfl
      have ha := hc (a := ['a']) (by simp)
      have hb := hc (a := ['b']) (by simp)
      simp only [WordContext.adjoin] at ha hb ⊢
      rcases u with _ | ⟨d, _ | ⟨d', u⟩⟩
      · simp only [mem_exampleLanguage_iff, List.nil_append, List.cons_append, List.cons.injEq,
          true_and, Char.reduceEq, false_and, false_or, or_false] at ha hb ⊢
        rcases ha with rfl | rfl <;> simp_all
      all_goals simp_all [mem_exampleLanguage_iff]
    rw [h] at hz
    simp at hz

end Cslib.Language
