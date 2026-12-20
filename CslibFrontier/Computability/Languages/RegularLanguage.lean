/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (additions to `Cslib/Computability/Languages/RegularLanguage.lean`)

public import CslibFrontier.Computability.Automata.NA.Map
public import Cslib.Computability.Languages.LanguageHom
public import Cslib.Computability.Languages.RegularLanguage
public import CslibFrontier.Foundations.Combinatorics.Words.Power
import CslibFrontier.Tactic.FinIndex
import Mathlib.Computability.MyhillNerode

/-!
# Further closure properties of regular languages

Regular languages are closed under images along letter maps (`Language.map`), the projection
step of the translation of monadic second-order logic into automata
[Thomas, Section 3][Thomas1997]. The alphabet may be infinite. Three families of languages defined
by the positions of letters are regular for every pair of letter predicates `p`, `q`: the words
all of whose letters satisfy `p`, the words with some letter satisfying `p`, and the words with a
letter satisfying `p` strictly before a letter satisfying `q`. They are the atomic languages of
the same translation; the first two are also stated over positions `w[i]`.

Languages given by conditions on words, `{w | P w}`, are closed under the connectives through
the existing CSLib closures, with no set-builder restatement: `hP.inf hQ` proves regularity of
`{w | P w ∧ Q w}`, and likewise `IsRegular.add` for `∨`, `IsRegular.compl` for `¬`, and
`IsRegular.top`/`IsRegular.zero` for `True`/`False`. Finite conjunctions over an index type are
`IsRegular.setOf_forall`.

## Main results

* `Cslib.Language.IsRegular.map`: the image of a regular language along a letter map is regular.
* `Cslib.Language.IsRegular.image`: the image of a regular language over a finite alphabet along a
  language homomorphism is regular.
* `Cslib.Language.IsRegular.setOf_forall_mem`, `Cslib.Language.IsRegular.setOf_exists_mem`,
  `Cslib.Language.IsRegular.setOf_exists_lt`, `Cslib.Language.IsRegular.setOf_forall_getElem`,
  `Cslib.Language.IsRegular.setOf_exists_getElem`: regularity of the positional languages.
* `Cslib.Language.IsRegular.setOf_forall`: regularity of a finite conjunction of regular
  conditions.
* `Cslib.Language.IsRegular.singleton`, `Cslib.Language.IsRegular.of_finite`: every singleton and
  every finite language is regular.
* `Cslib.Language.IsRegular.of_nfa`: any language recognized by a finite-state `NA.FinAcc` in any
  universe is regular.
* `Cslib.Language.IsRegular.leftQuotient`, `Cslib.Language.IsRegular.rightQuotient`: the left and
  right quotients of a regular language by an arbitrary language are regular.
* `Cslib.Language.IsRegular.setOf_head`: the words whose first letter satisfies a predicate form
  a regular language.
* `Cslib.Language.IsRegular.not_of_distinguishing`: Myhill–Nerode fooling-set criterion for
  non-regularity from an infinite family of pairwise distinguished prefixes.

## References

* [W. Thomas, *Languages, automata, and logic*][Thomas1997]
-/

public section

namespace Cslib.Language

open Automata Acceptor

variable {Symbol Symbol' : Type*}

/-- The image of a regular language along a letter map is regular. -/
theorem IsRegular.map (f : Symbol → Symbol') {l : Language Symbol} (h : l.IsRegular) :
    (Language.map f l).IsRegular := by
  rw [IsRegular.iff_nfa] at h ⊢
  obtain ⟨State, h_fin, nfa, rfl⟩ := h
  exact ⟨State, h_fin, nfa.map f, nfa.map_language_eq f⟩

/-- The words all of whose letters satisfy `p` form a regular language. -/
theorem IsRegular.setOf_forall_mem (p : Symbol → Prop) :
    Language.IsRegular {w : List Symbol | ∀ a ∈ w, p a} := by
  classical
  let M : DFA Symbol Bool := ⟨fun s a => s && decide (p a), true, {true}⟩
  have key (w : List Symbol) : ∀ s : Bool, M.evalFrom s w = (s && decide (∀ a ∈ w, p a)) := by
    induction w with
    | nil => simp [DFA.evalFrom_nil]
    | cons a w ih => simp [M, DFA.evalFrom_cons, ih, Bool.and_assoc, Bool.decide_and]
  refine ⟨Bool, inferInstance, M, ?_⟩
  ext w
  rw [DFA.mem_accepts, DFA.eval, key]
  change (true && decide (∀ a ∈ w, p a)) ∈ ({true} : Set Bool) ↔ ∀ a ∈ w, p a
  simp

/-- The words with some letter satisfying `p` form a regular language. -/
theorem IsRegular.setOf_exists_mem (p : Symbol → Prop) :
    Language.IsRegular {w : List Symbol | ∃ a ∈ w, p a} := by
  have h : ({w : List Symbol | ∃ a ∈ w, p a} : Language Symbol) = {w | ∀ a ∈ w, ¬ p a}ᶜ := by
    ext w
    simp
  exact h ▸ (IsRegular.setOf_forall_mem _).compl

private theorem exists_lt_iff_mem_mul (p q : Symbol → Prop) (w : List Symbol) :
    (∃ i j : Fin w.length, i < j ∧ p w[i] ∧ q w[j]) ↔
      ∃ a ∈ ({w : List Symbol | ∃ a ∈ w, p a} : Language Symbol),
        ∃ b ∈ ({w : List Symbol | ∃ a ∈ w, q a} : Language Symbol), a ++ b = w := by
  constructor
  · rintro ⟨i, j, hij, hi, hj⟩
    refine ⟨w.take j, ⟨w[i], ?_, hi⟩, w.drop j, ⟨w[j], ?_, hj⟩, List.take_append_drop _ _⟩
    · rw [List.mem_iff_getElem]
      exact ⟨i, by rw [List.length_take]; omega, by simp⟩
    · rw [List.mem_iff_getElem]
      exact ⟨0, by rw [List.length_drop]; omega, by simp⟩
  · rintro ⟨a, ⟨x, hxa, hx⟩, b, ⟨y, hyb, hy⟩, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hxa
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hyb
    refine ⟨⟨i, by simp; omega⟩, ⟨a.length + j, by simp; omega⟩, ?_, ?_, ?_⟩
    · fin_index
    · simpa [List.getElem_append_left hi] using hx
    · simpa [List.getElem_append_right] using hy

/-- The words with a letter satisfying `p` strictly before a letter satisfying `q` form a regular
language. -/
theorem IsRegular.setOf_exists_lt (p q : Symbol → Prop) :
    Language.IsRegular {w : List Symbol | ∃ i j : Fin w.length, i < j ∧ p w[i] ∧ q w[j]} := by
  have h := IsRegular.mul (IsRegular.setOf_exists_mem p) (IsRegular.setOf_exists_mem q)
  refine (congrArg Language.IsRegular (Set.ext fun w => ?_)).mp h
  exact Language.mem_mul.trans (exists_lt_iff_mem_mul p q w).symm

/-- The words all of whose positions carry a letter satisfying `p` form a regular language. -/
theorem IsRegular.setOf_forall_getElem (p : Symbol → Prop) :
    Language.IsRegular {w : List Symbol | ∀ i : Fin w.length, p w[i]} :=
  (congrArg Language.IsRegular (Set.ext fun _ => List.forall_mem_iff_get)).mp
    (IsRegular.setOf_forall_mem p)

/-- The words with some position carrying a letter satisfying `p` form a regular language. -/
theorem IsRegular.setOf_exists_getElem (p : Symbol → Prop) :
    Language.IsRegular {w : List Symbol | ∃ i : Fin w.length, p w[i]} :=
  (congrArg Language.IsRegular (Set.ext fun _ => List.exists_mem_iff_get)).mp
    (IsRegular.setOf_exists_mem p)

/-- A finite conjunction of regular conditions on words is regular. -/
theorem IsRegular.setOf_forall {ι : Type*} [Finite ι] {P : ι → List Symbol → Prop}
    (h : ∀ i, Language.IsRegular {w | P i w}) : Language.IsRegular {w | ∀ i, P i w} := by
  refine (congrArg Language.IsRegular (Set.ext fun w => ?_)).mp
    (IsRegular.iInf (s := Set.univ) fun i _ => h i)
  exact Set.mem_iInter₂.trans (by simp)

/-- A single word forms a regular language. -/
theorem IsRegular.singleton (w : List Symbol) : ({w} : Language Symbol).IsRegular := by
  induction w with
  | nil => exact IsRegular.one
  | cons a w ih =>
    refine (congrArg Language.IsRegular (Set.ext fun v => ?_)).mp
      (IsRegular.mul (IsRegular.char a) ih)
    change v ∈ ({[a]} * {w} : Language Symbol) ↔ v = a :: w
    rw [Language.mem_mul]
    exact ⟨fun ⟨x, hx, y, hy, h⟩ => by
      rw [← h, show x = [a] from hx, show y = w from hy]; rfl,
      fun h => ⟨[a], rfl, w, rfl, (show v = a :: w from h).symm⟩⟩

/-- Every finite language is regular. -/
theorem IsRegular.of_finite {l : Language Symbol} (h : Set.Finite (α := List Symbol) l) :
    l.IsRegular := by
  induction l, h using Set.Finite.induction_on with
  | empty => exact IsRegular.zero
  | @insert w s _ _ ih =>
    exact (congrArg Language.IsRegular (Set.insert_eq w s).symm).mp
      ((IsRegular.singleton w).add ih)

/-- The image of a regular language over a finite alphabet along a language homomorphism is
regular. -/
theorem IsRegular.image [Finite Symbol] (h : _root_.Language.Hom Symbol Symbol')
    {l : _root_.Language Symbol} (hl : l.IsRegular) : (l.image h).IsRegular := by
  obtain ⟨r, rfl⟩ := IsRegular.iff_regex.mp hl
  clear hl
  induction r with
  | zero =>
    simp [_root_.Language.image_zero]
  | epsilon =>
    simp [_root_.Language.image_one]
  | char a =>
    simpa [RegularExpression.matches'_char, _root_.Language.image_singleton] using
      IsRegular.singleton (h [a])
  | plus r₁ r₂ ih₁ ih₂ =>
    simpa [RegularExpression.matches'_add, _root_.Language.image_add] using
      IsRegular.add ih₁ ih₂
  | comp r₁ r₂ ih₁ ih₂ =>
    simpa [RegularExpression.matches'_mul, _root_.Language.image_mul] using
      IsRegular.mul ih₁ ih₂
  | star r ih =>
    simpa [RegularExpression.matches'_star, _root_.Language.image_kstar] using
      IsRegular.kstar ih

/-- Any language accepted by a nondeterministic automaton with finitely many states in any
universe is regular. -/
theorem IsRegular.of_nfa {State : Type*} [Finite State] (na : NA.FinAcc State Symbol) :
    (Acceptor.language na).IsRegular := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin State
  let lts' : LTS (Fin n) Symbol := ⟨fun s a t => na.Tr (e.symm s) a (e.symm t)⟩
  have hmtr : ∀ s t w, na.MTr s w t ↔ lts'.MTr (e s) w (e t) := by
    intro s t w
    induction w generalizing s with
    | nil => simp
    | cons a w ih =>
      constructor
      · intro h
        cases h with
        | stepL htr hrest => exact .stepL (by simpa [lts'] using htr) ((ih _).mp hrest)
      · intro h
        cases h with
        | stepL htr hrest =>
          exact .stepL (by simpa [lts'] using htr)
            ((ih _).mpr (by simpa [e.apply_symm_apply] using hrest))
  refine IsRegular.iff_nfa.mpr ⟨Fin n, inferInstance,
    ⟨⟨lts', e '' na.start⟩, e '' na.accept⟩, ?_⟩
  ext w
  simp only [Acceptor.mem_language, Acceptor.Accepts]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, h⟩
    exact ⟨s, hs, t, ht, (hmtr s t w).mpr h⟩
  · rintro ⟨s, hs, t, ht, h⟩
    exact ⟨e s, ⟨s, hs, rfl⟩, e t, ⟨t, ht, rfl⟩, (hmtr s t w).mp h⟩

/-- The left quotient of a regular language by an arbitrary language is regular. -/
theorem IsRegular.leftQuotient (v : Language Symbol) {l : Language Symbol} (h : l.IsRegular) :
    Language.IsRegular ({u | ∃ x ∈ v, x ++ u ∈ l} : Language Symbol) := by
  rw [IsRegular.iff_nfa] at h
  obtain ⟨State, hfin, na, rfl⟩ := h
  refine IsRegular.iff_nfa.mpr ⟨State, hfin,
    ⟨⟨na.toLTS, {r | ∃ s ∈ na.start, ∃ x ∈ v, na.MTr s x r}⟩, na.accept⟩, ?_⟩
  ext u
  simp only [Acceptor.mem_language, Acceptor.Accepts]
  constructor
  · rintro ⟨r, ⟨s, hs, x, hx, h1⟩, t, ht, h2⟩
    exact ⟨x, hx, s, hs, t, ht, h1.comp _ h2⟩
  · rintro ⟨x, hx, s, hs, t, ht, h⟩
    obtain ⟨r, h1, h2⟩ := LTS.MTr.split h
    exact ⟨r, ⟨s, hs, x, hx, h1⟩, t, ht, h2⟩

/-- The right quotient of a regular language by an arbitrary language is regular. -/
theorem IsRegular.rightQuotient (v : Language Symbol) {l : Language Symbol} (h : l.IsRegular) :
    Language.IsRegular ({x | ∃ y ∈ v, x ++ y ∈ l} : Language Symbol) := by
  obtain ⟨State, hfin, M, rfl⟩ := IsRegular.iff_dfa.1 h
  refine IsRegular.iff_dfa.2 ⟨State, hfin, ⟨M.toDA, {s | ∃ y ∈ v, M.mtr s y ∈ M.accept}⟩, ?_⟩
  ext x
  change (∃ y ∈ v, M.mtr (M.mtr M.start x) y ∈ M.accept) ↔
    ∃ y ∈ v, M.mtr M.start (x ++ y) ∈ M.accept
  simp only [FLTS.mtr_append_eq]

/-- The words whose first letter satisfies `p` form a regular language. -/
theorem IsRegular.setOf_head (p : Symbol → Prop) :
    Language.IsRegular {w : List Symbol | ∃ a t, w = a :: t ∧ p a} := by
  let na : NA.FinAcc Bool Symbol :=
    { Tr := fun s a s' => (s = false ∧ s' = true ∧ p a) ∨ (s = true ∧ s' = true)
      start := {false}
      accept := {true} }
  have htrue : ∀ t : List Symbol, na.MTr true t true := by
    intro t
    induction t with
    | nil => exact .refl
    | cons _ _ ih => exact .stepL (Or.inr ⟨rfl, rfl⟩) ih
  refine IsRegular.iff_nfa.mpr ⟨Bool, inferInstance, na, ?_⟩
  ext w
  simp only [Acceptor.mem_language, Acceptor.Accepts, Set.mem_singleton_iff, exists_eq_left, na]
  cases w with
  | nil =>
    constructor
    · intro h
      cases LTS.MTr.nil_eq _ h
    · rintro ⟨_, _, h, _⟩
      cases h
  | cons a t =>
    constructor
    · intro h
      obtain ⟨r, htr, _⟩ := LTS.MTr.cons_iff.mp h
      rcases htr with ⟨_, _, ha⟩ | ⟨hfalse, _⟩
      · exact ⟨a, t, rfl, ha⟩
      · cases hfalse
    · rintro ⟨_, _, hcons, ha⟩
      obtain ⟨rfl, rfl⟩ := List.cons.inj hcons
      exact .stepL (Or.inl ⟨rfl, rfl, ha⟩) (htrue t)

/-- Myhill–Nerode criterion for non-regularity: if an infinite family of prefixes and suffixes
`p, z : ι → List Symbol` indexed by a linearly ordered infinite type satisfies `p k ++ z k ∈ L`
for all `k` and `p j ++ z k ∉ L` whenever `k < j`, then `L` is not regular. -/
theorem IsRegular.not_of_distinguishing {ι : Type*} [LinearOrder ι] [Infinite ι]
    {L : _root_.Language Symbol} (p z : ι → List Symbol)
    (hin : ∀ k, p k ++ z k ∈ L) (hout : ∀ k j, k < j → p j ++ z k ∉ L) : ¬ L.IsRegular := by
  intro hreg
  have hinj : Function.Injective fun n => L.leftQuotient (p n) := by
    intro j k heq
    dsimp only at heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hjk | hkj
    · have h1 : z j ∈ L.leftQuotient (p k) := heq ▸ (hin j : z j ∈ L.leftQuotient (p j))
      exact hout j k hjk h1
    · have h1 : z k ∈ L.leftQuotient (p j) := heq.symm ▸ (hin k : z k ∈ L.leftQuotient (p k))
      exact hout k j hkj h1
  exact Set.infinite_range_of_injective hinj
    (hreg.finite_range_leftQuotient.subset (Set.range_comp_subset_range p L.leftQuotient))

end Cslib.Language
