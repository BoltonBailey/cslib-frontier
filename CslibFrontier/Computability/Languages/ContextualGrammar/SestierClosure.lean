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
import Mathlib.Data.Set.Finite.Basic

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
* Marcus's *grammatical category* `G(X)`: `X` together with the strings dominated by every string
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
* `Cslib.Language.grammaticalCategory_subset_sestierClosure`: `G(X) ⊆ K(X)` for nonempty `X`.
* `Cslib.Language.grammaticalCategory_distributionalClass`: `G(X) = K(X)` when `X` is a
  distributional class.
* `Cslib.Language.grammaticalCategory_idem`, `Cslib.Language.exists_eq_grammaticalCategory_iff`:
  `G(G(X)) = G(X)`, so `X` is a grammatical category iff `G(X) = X`.
* `Cslib.Language.grammaticalCategory_sestierClosure`: every nonempty Sestier closure is a
  grammatical category.
* `Cslib.Language.exists_grammaticalCategory_not_closed`: the converse fails even for a nonempty
  set `X` with nonempty `contexts L X` in a finite language `L`.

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

/-- Marcus's grammatical category `G(X)` [Marcus1997, pp. 220–221]: `X` together with all strings
dominated by every string of `X`. Here `∀ x ∈ X` formalizes the universal reading of the definition
on p. 220 ("dominated by any string in `X`"), supported by the graph formulation on p. 221 ("each
string in `X` dominates each string in `Y`"). -/
@[expose] def grammaticalCategory (L : Language α) (X : Set (List α)) : Set (List α) :=
  X ∪ {y | ∀ x ∈ X, Dominates L x y}

/-- Kunze's category `K(X)`: `X` together with every set `Y` of strings such that every context
accepting all strings of `X` also accepts all strings of `Y`. -/
@[expose] def kunzeCategory (L : Language α) (X : Set (List α)) : Set (List α) :=
  X ∪ ⋃₀ {Y | contexts L X ⊆ contexts L Y}

/-- The distributional class of `x`: strings accepted by exactly the same contexts as `x`. -/
@[expose] def distributionalClass (L : Language α) (x : List α) : Set (List α) :=
  {y | contexts L {y} = contexts L {x}}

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

theorem subset_grammaticalCategory (X : Set (List α)) : X ⊆ grammaticalCategory L X :=
  Set.subset_union_left

/-- **The grammatical category of a nonempty set is contained in its Kunze category**
[Marcus1997, p. 221]: `G(X) ⊆ K(X) = φ(X)` when `X` is nonempty (at `X = ∅`,
`G(∅) = Set.univ` whereas `φ(∅) = ∅` when `L = ∅`). -/
theorem grammaticalCategory_subset_sestierClosure {X : Set (List α)} (hX : X.Nonempty) :
    grammaticalCategory L X ⊆ sestierClosure L X := by
  rintro y (hy | hy)
  · exact (sestierClosure L).le_closure X hy
  · obtain ⟨x, hx⟩ := hX
    exact mem_sestierClosure_iff.mpr <|
      (upperPolar_anti _ (Set.singleton_subset_iff.mpr hx)).trans
        (dominates_iff_contexts_subset.mp (hy x hx))

/-- `G(G(X)) = G(X)` [Marcus1997, p. 221]. -/
theorem grammaticalCategory_idem (X : Set (List α)) :
    grammaticalCategory L (grammaticalCategory L X) = grammaticalCategory L X :=
  Set.Subset.antisymm
    (Set.union_subset Set.Subset.rfl fun _ hz =>
      Or.inr fun x hx => hz x (subset_grammaticalCategory X hx))
    (subset_grammaticalCategory _)

/-- `X` is a grammatical category of some set iff `G(X) = X` [Marcus1997, p. 221]. -/
theorem exists_eq_grammaticalCategory_iff {X : Set (List α)} :
    (∃ U, X = grammaticalCategory L U) ↔ grammaticalCategory L X = X := by
  refine ⟨?_, fun h => ⟨X, h.symm⟩⟩
  rintro ⟨U, rfl⟩
  exact grammaticalCategory_idem U

/-- **Every nonempty Sestier closure is a grammatical category** [Marcus1997, p. 221]:
`G(φ(X)) = φ(X)` whenever `φ(X)` is nonempty (in particular whenever `X` is nonempty, since
`X ⊆ φ(X)`). -/
theorem grammaticalCategory_sestierClosure {X : Set (List α)}
    (hX : (sestierClosure L X).Nonempty) :
    grammaticalCategory L (sestierClosure L X) = sestierClosure L X :=
  Set.Subset.antisymm
    ((grammaticalCategory_subset_sestierClosure hX).trans ((sestierClosure L).idempotent X).le)
    (subset_grammaticalCategory _)

/-- **On distributional classes, grammatical and Kunze categories agree** [Marcus1997,
p. 221]. -/
theorem grammaticalCategory_distributionalClass (x : List α) :
    grammaticalCategory L (distributionalClass L x) =
      kunzeCategory L (distributionalClass L x) := by
  rw [kunzeCategory_eq_sestierClosure]
  have hx : x ∈ distributionalClass L x := rfl
  refine Set.Subset.antisymm (grammaticalCategory_subset_sestierClosure ⟨x, hx⟩) ?_
  intro y hy
  refine Or.inr fun z hz => dominates_iff_contexts_subset.mpr ?_
  refine Set.Subset.trans (fun c hc => ?_) (mem_sestierClosure_iff.mp hy)
  rw [mem_contexts]
  intro w hw
  have hwc : c ∈ contexts L {w} := by
    change contexts L {w} = contexts L {x} at hw
    change contexts L {z} = contexts L {x} at hz
    rw [hw, ← hz]
    exact hc
  exact mem_contexts.mp hwc w rfl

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

private theorem adjoin_singleton_eq_pair_iff {c : WordContext α} {x a b : α} :
    c.adjoin [x] = [a, b] ↔ (x = a ∧ c = ⟨[], [b]⟩) ∨ (x = b ∧ c = ⟨[a], []⟩) := by
  rcases c with ⟨_ | ⟨l₁, _ | ⟨l₂, ls⟩⟩, r⟩
  · simp only [WordContext.adjoin, List.nil_append, List.cons_append, List.cons.injEq,
      WordContext.mk.injEq, true_and, reduceCtorEq, false_and, and_false, or_false]
  · simp only [WordContext.adjoin, List.cons_append, List.nil_append, List.cons.injEq,
      WordContext.mk.injEq, reduceCtorEq, false_and, and_false, false_or]
    tauto
  · simp only [WordContext.adjoin, List.cons_append, List.cons.injEq, List.append_eq_nil_iff,
      WordContext.mk.injEq, reduceCtorEq, false_and, and_false, or_self]

/-- **Not every nonempty grammatical category is closed** [Marcus1997, p. 221]: in the finite
language `{ap, aq, bq, br, zq}`, the nonempty set `{a, b}` (with nonempty shared contexts
`contexts L X`, containing `(ε, q)`) is a grammatical category (no string is dominated by both `a`
and `b`), but its Sestier closure also contains `z`, which is accepted by the sole context `(ε, q)`
shared by `a` and `b`. -/
theorem exists_grammaticalCategory_not_closed :
    ∃ (L : Language Char) (X : Set (List Char)),
      X.Nonempty ∧ (L : Set (List Char)).Finite ∧ (contexts L X).Nonempty ∧
        grammaticalCategory L X = X ∧ sestierClosure L X ≠ X := by
  refine ⟨exampleLanguage, {['a'], ['b']}, ⟨['a'], Or.inl rfl⟩,
    ((((Set.finite_singleton _).insert _).insert _).insert _).insert _,
    ⟨⟨[], ['q']⟩, ?_⟩, ?_, ?_⟩
  · rw [mem_contexts]
    rintro x (rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  · refine Set.Subset.antisymm (Set.union_subset Set.Subset.rfl fun y hy => ?_)
      (subset_grammaticalCategory _)
    have h₁ : (⟨[], ['p']⟩ : WordContext Char).adjoin y ∈ exampleLanguage :=
      hy ['a'] (Or.inl rfl) ⟨[], ['p']⟩ (Or.inl rfl)
    obtain ⟨d, rfl⟩ := eq_of_append_singleton_mem h₁
    simp only [WordContext.adjoin, List.nil_append, List.cons_append, mem_exampleLanguage_iff,
      List.cons.injEq, and_true, Char.reduceEq, and_false, or_self, or_false] at h₁
    exact Or.inl (congrArg (· :: []) h₁)
  · intro h
    have hz : ['z'] ∈ sestierClosure exampleLanguage {['a'], ['b']} := by
      rw [mem_sestierClosure_iff]
      intro c hc
      rw [mem_contexts] at hc ⊢
      intro z hz'
      rw [Set.mem_singleton_iff.mp hz']
      have ha : c.adjoin ['a'] ∈ exampleLanguage := hc ['a'] (Or.inl rfl)
      have hb : c.adjoin ['b'] ∈ exampleLanguage := hc ['b'] (Or.inr rfl)
      simp only [mem_exampleLanguage_iff, adjoin_singleton_eq_pair_iff, Char.reduceEq, true_and,
        false_and, or_false, false_or] at ha hb
      rcases ha with rfl | rfl
      · simp only [WordContext.mk.injEq, List.cons.injEq, and_true, true_and, Char.reduceEq,
          or_self] at hb
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    rw [h] at hz
    rcases hz with hza | hzb
    · injection hza with hza'
      exact absurd hza' (by decide)
    · injection hzb with hzb'
      exact absurd hzb' (by decide)

/-! ### Non-vacuity, non-monotonicity, and empty-set boundary witnesses -/

-- Positive universal-domination witness: in `{ap, bq, dp, dq}`, `d` is dominated by both `a` and
-- `b` and therefore lies in `grammaticalCategory L' {a, b} \ {a, b}`.
private example :
    let L' : Language Char := {['a', 'p'], ['b', 'q'], ['d', 'p'], ['d', 'q']}
    let X : Set (List Char) := {['a'], ['b']}
    ['d'] ∈ grammaticalCategory L' X ∧ ['d'] ∉ X := by
  refine ⟨Or.inr ?_, ?_⟩
  · rintro x (rfl | rfl) c hc
    · change c.adjoin ['a'] ∈ ({['a', 'p'], ['b', 'q'], ['d', 'p'], ['d', 'q']} : Set _) at hc
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, adjoin_singleton_eq_pair_iff,
        Char.reduceEq, true_and, false_and, or_false] at hc
      subst hc
      exact Or.inr (Or.inr (Or.inl rfl))
    · change c.adjoin ['b'] ∈ ({['a', 'p'], ['b', 'q'], ['d', 'p'], ['d', 'q']} : Set _) at hc
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, adjoin_singleton_eq_pair_iff,
        Char.reduceEq, true_and, false_and, or_false, false_or] at hc
      subst hc
      exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (hda | hdb)
    · injection hda with hda'
      exact absurd hda' (by decide)
    · injection hdb with hdb'
      exact absurd hdb' (by decide)

-- Negative & non-monotonicity witness: in `L = {ap, bq, cp, cr}`, `c ∈ G(L, {a})` whereas
-- `c ∉ G(L, {a, b})` (since `(ε, q)` accepts `b` in `L` but rejects `c`), proving `{a} ⊆ {a, b}`
-- yet `G(L, {a}) ⊈ G(L, {a, b})`.
private example :
    let L : Language Char := {['a', 'p'], ['b', 'q'], ['c', 'p'], ['c', 'r']}
    let X : Set (List Char) := {['a'], ['b']}
    ['c'] ∈ grammaticalCategory L {['a']} ∧
      ['c'] ∉ grammaticalCategory L X ∧
      ¬ grammaticalCategory L {['a']} ⊆ grammaticalCategory L X := by
  let L : Language Char := {['a', 'p'], ['b', 'q'], ['c', 'p'], ['c', 'r']}
  let X : Set (List Char) := {['a'], ['b']}
  have hmem : ['c'] ∈ grammaticalCategory L {['a']} := by
    refine Or.inr ?_
    rintro x rfl c hc
    change c.adjoin ['a'] ∈ ({['a', 'p'], ['b', 'q'], ['c', 'p'], ['c', 'r']} : Set _) at hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, adjoin_singleton_eq_pair_iff,
      Char.reduceEq, true_and, false_and, or_false] at hc
    subst hc
    exact Or.inr (Or.inr (Or.inl rfl))
  have hnot : ['c'] ∉ grammaticalCategory L X := by
    rintro ((hca | hcb) | hdom)
    · injection hca with hca'
      exact absurd hca' (by decide)
    · injection hcb with hcb'
      exact absurd hcb' (by decide)
    · have hcq : (⟨[], ['q']⟩ : WordContext Char).adjoin ['c'] ∈ L :=
        hdom ['b'] (Or.inr rfl) ⟨[], ['q']⟩ (Or.inr (Or.inl rfl))
      change ['c', 'q'] ∈ ({['a', 'p'], ['b', 'q'], ['c', 'p'], ['c', 'r']} : Set (List Char))
        at hcq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, List.cons.injEq, and_true,
        Char.reduceEq, and_false, or_self] at hcq
  exact ⟨hmem, hnot, fun hsub => hnot (hsub hmem)⟩

-- Empty-set boundary witness (`L = ∅, X = ∅`): `G(∅, ∅) = Set.univ` whereas `φ(∅, ∅) = ∅`,
-- confirming that the nonemptiness guards in `grammaticalCategory_subset_sestierClosure` and
-- `grammaticalCategory_sestierClosure` are sharp.
private example :
    let L : Language Char := (∅ : Set (List Char))
    grammaticalCategory L ∅ = Set.univ ∧
      sestierClosure L ∅ = ∅ ∧
      ¬ grammaticalCategory L ∅ ⊆ sestierClosure L ∅ ∧
      grammaticalCategory L (sestierClosure L ∅) ≠ sestierClosure L ∅ := by
  let L : Language Char := (∅ : Set (List Char))
  have hG : grammaticalCategory L ∅ = Set.univ :=
    Set.eq_univ_of_forall fun _ => Or.inr fun _ hx => hx.elim
  have hS : sestierClosure L ∅ = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hy =>
      mem_strings.mp hy ⟨[], []⟩ (mem_contexts.mpr fun _ hx => hx.elim)
  refine ⟨hG, hS, fun hsub => ?_, fun heq => ?_⟩
  · exact Set.notMem_empty ([] : List Char) (hS ▸ hsub (hG.symm ▸ Set.mem_univ []))
  · rw [hS, hG] at heq
    exact Set.notMem_empty ([] : List Char) (heq ▸ Set.mem_univ [])

end Cslib.Language
