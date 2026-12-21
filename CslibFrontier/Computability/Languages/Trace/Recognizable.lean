/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.StarFree
public import CslibFrontier.Computability.Languages.Trace.FoataNormalForm
public import CslibFrontier.Computability.Languages.Trace.LexNormalForm
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

import CslibFrontier.Computability.Languages.RegularLanguage

/-!
# Recognizable trace languages, closure properties, and normal-form regularity

A trace language `T : Set (Trace I)` is **recognizable** (`Trace.IsRecognizable I T`) if it is the
preimage of a subset of a finite monoid under a monoid homomorphism from `Trace I`
(Diekert and Métivier, *Handbook of Formal Languages*, Vol. 3, Ch. 8 [DiekertMetivier1997]).

This module establishes the core algebraic and language-theoretic results for recognizable trace
languages on top of `Trace I`, `Trace.FoataNormalForm`, and `Trace.IsLexNormalForm`:

* **Syntactic characterization:** `T` is recognizable if and only if its word linearization
  `Trace.wordLanguage I T = Trace.ofList I ⁻¹' T` is a regular word language
  (`Trace.isRecognizable_iff_isRegular_wordLanguage`), over an arbitrary universe `α : Type u`.
* **Boolean and product closure:** recognizable trace languages are closed under Boolean
  operations, finite subsets (over any alphabet), and trace concatenation `T₁ * T₂` over finite
  alphabets (`Trace.IsRecognizable.mul`), proved via Levi's lemma (`Trace.mul_eq_mul_iff`)
  [CoriPerrin1985; DiekertMetivier1997]. An explicit infinite-alphabet counterexample
  (`Trace.exists_not_isRecognizable_mul_infinite`) shows that `[Finite α]` is necessary.
* **Normal-form languages:** over a finite alphabet, both the lexicographic normal-form language
  (`Trace.isStarFree_lexNFLanguage`) and the Cartier–Foata step language
  (`Trace.isStarFree_foataNFLanguage`) are star-free (hence regular), and every recognizable trace
  language has regular lexicographic and Cartier–Foata normal-form languages
  (`Trace.IsRecognizable.isRegular_lexLanguage`, `Trace.IsRecognizable.isRegular_foataLanguage`).
* **Cyclic star dichotomy:** over an arbitrary (possibly infinite) alphabet, the cyclic trace
  language `Set.range (t ^ ·)` is recognizable if and only if `t = 1` or the dependence graph `Iᶜ`
  induced on `t.alphabet` is connected (`Trace.isRecognizable_powers_iff`) [Metivier1988;
  DiekertMetivier1997]. In particular, when `I.Adj a b`,
  `Set.range ((Trace.of I a * Trace.of I b) ^ ·)` is not recognizable
  (`Trace.not_isRecognizable_powers_of_adj`).

## Main definitions

* `Cslib.Language.Trace.wordLanguage`, `Trace.traceClosure`, `Trace.IsTraceClosed`: word
  linearization, trace closure, and trace-closed word languages.
* `Cslib.Language.Trace.IsRecognizable`: recognizability of a trace language by a finite monoid.
* `Cslib.Language.Trace.foataNFLanguage`, `Trace.foataLanguage`: Cartier–Foata normal-form step
  languages over `Trace.Step I`.
* `Cslib.Language.Trace.lexNFLanguage`, `Trace.lexLanguage`: lexicographic normal-form word
  languages.
* `Cslib.Language.Trace.IsConnectedTrace`: connectedness of the dependence graph on a trace's
  alphabet.

## Main results

* `Cslib.Language.Trace.isRecognizable_iff_isRegular_wordLanguage`: recognizable trace languages
  correspond to regular trace-closed word languages [DiekertMetivier1997].
* `Cslib.Language.Trace.IsRecognizable.mul`: closure of recognizable trace languages under
  concatenation over finite alphabets via Levi's lemma [CoriPerrin1985; DiekertMetivier1997].
* `Cslib.Language.Trace.exists_not_isRecognizable_mul_infinite`: concatenation of recognizable
  trace languages can fail to be recognizable over infinite alphabets.
* `Cslib.Language.Trace.isStarFree_lexNFLanguage`, `Trace.isStarFree_foataNFLanguage`,
  `Trace.IsRecognizable.isRegular_lexLanguage`, `Trace.IsRecognizable.isRegular_foataLanguage`:
  star-freeness and regularity of normal-form languages [DiekertMetivier1997].
* `Cslib.Language.Trace.IsConnectedTrace.isRecognizable_powers`,
  `Trace.isRecognizable_powers_iff`, `Trace.not_isRecognizable_powers_of_adj`: Métivier's
  connectedness characterization of recognizable cyclic trace languages [Metivier1988;
  DiekertMetivier1997].

## References

* [R. Cori and D. Perrin, *Automates et commutations partielles*][CoriPerrin1985]
* [V. Diekert and Y. Métivier, *Partial Commutation and Traces*][DiekertMetivier1997]
* [Y. Métivier, *On Recognizable Subsets of Free Partially Commutative Monoids*][Metivier1988]
-/

public section

namespace Cslib.Language.Trace

open scoped Pointwise Computability

universe u

variable {α : Type u}

/-! ### Word linearizations, trace closure, and recognizability -/

/-- The word language of all linearizations of traces in `T`. -/
@[expose] def wordLanguage (I : SimpleGraph α) (T : Set (Trace I)) : _root_.Language α :=
  Trace.ofList I ⁻¹' T

/-- The trace closure of a word language `L`: all words trace-equivalent to some word in `L`. -/
@[expose] def traceClosure (I : SimpleGraph α) (L : _root_.Language α) : _root_.Language α :=
  {w | ∃ u ∈ L, Trace.ofList I u = Trace.ofList I w}

/-- A word language is trace-closed if membership is invariant under trace equivalence. -/
@[expose] def IsTraceClosed (I : SimpleGraph α) (L : _root_.Language α) : Prop :=
  ∀ u v, Trace.ofList I u = Trace.ofList I v → u ∈ L → v ∈ L

theorem traceClosure_eq_wordLanguage_image (I : SimpleGraph α) (L : _root_.Language α) :
    traceClosure I L = wordLanguage I (Trace.ofList I '' L) := rfl

theorem isTraceClosed_wordLanguage (I : SimpleGraph α) (T : Set (Trace I)) :
    IsTraceClosed I (wordLanguage I T) := fun _ _ huv hu => by
  change Trace.ofList I _ ∈ T
  exact huv ▸ hu

theorem isTraceClosed_iff_traceClosure_eq (I : SimpleGraph α) (L : _root_.Language α) :
    IsTraceClosed I L ↔ traceClosure I L = L :=
  ⟨fun h => Set.ext fun w => ⟨fun ⟨u, hu, huv⟩ => h u w huv hu, fun hw => ⟨w, hw, rfl⟩⟩,
    fun h u _ huv hu => h ▸ ⟨u, hu, huv⟩⟩

/-- A trace language `T` is recognizable if it is the preimage of a subset of a finite monoid under
a monoid homomorphism out of `Trace I` [DiekertMetivier1997]. -/
@[expose] def IsRecognizable (I : SimpleGraph α) (T : Set (Trace I)) : Prop :=
  ∃ (M : Type) (_ : Monoid M) (_ : Finite M) (h : Trace I →* M) (P : Set M), h ⁻¹' P = T

/-- Transfer recognizability by a finite monoid in universe `u` down to `Type 0`. -/
private theorem isRecognizable_of_finite_monoid {I : SimpleGraph α} {T : Set (Trace I)}
    {M : Type u} [Monoid M] [Finite M] (f : Trace I →* M) (P : Set M) (hP : f ⁻¹' P = T) :
    IsRecognizable I T := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin M
  let : Monoid (Fin n) := e.symm.monoid
  let g : Trace I →* Fin n :=
    { toFun := fun t => e (f t)
      map_one' := congrArg e (map_one f)
      map_mul' := fun x y => by
        change e (f (x * y)) = e (e.symm (e (f x)) * e.symm (e (f y)))
        simp [map_mul] }
  exact ⟨Fin n, inferInstance, inferInstance, g, e '' P, Set.ext fun t => by
    simpa only [Set.mem_preimage, MonoidHom.coe_mk, OneHom.coe_mk, g,
      e.injective.mem_set_image] using Set.ext_iff.mp hP t⟩

/-- A trace language is recognizable if and only if its word linearization is regular
[DiekertMetivier1997]. -/
theorem isRecognizable_iff_isRegular_wordLanguage (I : SimpleGraph α) (T : Set (Trace I)) :
    IsRecognizable I T ↔ (wordLanguage I T).IsRegular := by
  classical
  constructor
  · rintro ⟨M, _, _, f, P, rfl⟩
    let d : DFA α M := ⟨fun m a => m * f (Trace.of I a), 1, P⟩
    have heval (w : List α) (m : M) : d.evalFrom m w = m * f (Trace.ofList I w) := by
      induction w generalizing m with
      | nil => simp [d]
      | cons a w ih => rw [DFA.evalFrom_cons, ih, ofList_cons, map_mul, mul_assoc]
    refine ⟨M, Fintype.ofFinite M, d, ?_⟩
    ext w
    simp only [DFA.mem_accepts, DFA.eval, heval, one_mul, d]
    rfl
  · rintro ⟨State, _, d, hd⟩
    let c : Con (Trace I) :=
      { r := fun t₁ t₂ => ∀ x y, x * t₁ * y ∈ T ↔ x * t₂ * y ∈ T
        iseqv := ⟨fun _ _ _ => Iff.rfl, fun h x y => (h x y).symm,
          fun h₁ h₂ x y => (h₁ x y).trans (h₂ x y)⟩
        mul' := fun {x₁ x₂ y₁ y₂} h₁ h₂ x y =>
          (show x * (x₁ * y₁) * y ∈ T ↔ x * x₂ * (y₁ * y) ∈ T by
            simpa only [mul_assoc] using h₁ x (y₁ * y)).trans
            (by simpa only [mul_assoc] using h₂ (x * x₂) y) }
    let tr (w : List α) (s : State) : State := d.evalFrom s w
    have htr : ∀ {u v}, tr u = tr v → c (Trace.ofList I u) (Trace.ofList I v) :=
      fun {u v} huv x y =>
      x.induction_on fun p => y.induction_on fun q => by
        have hmem (w : List α) : p ++ w ++ q ∈ d.accepts ↔ Trace.ofList I (p ++ w ++ q) ∈ T :=
          Set.ext_iff.mp hd _
        simp only [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append, ofList_append] at hmem
        rw [← hmem u, ← hmem v]
        exact (congrArg
          (fun f : State → State => d.evalFrom (f (d.evalFrom d.start p)) q ∈ d.accept)
          huv).to_iff
    have : Finite c.Quotient := Finite.of_surjective
      (fun p : Set.range tr => c.mk' (Trace.ofList I p.prop.choose)) fun q => by
        obtain ⟨t, rfl⟩ := Quotient.exists_rep q
        obtain ⟨w, rfl⟩ := ofList_surjective I t
        have hw : tr w ∈ Set.range tr := ⟨w, rfl⟩
        exact ⟨⟨tr w, hw⟩, Quotient.sound (htr hw.choose_spec)⟩
    exact isRecognizable_of_finite_monoid c.mk' (c.mk' '' T) <| Set.ext fun t =>
      ⟨fun ⟨t', ht', heq⟩ => by
        have h := (Con.eq c).mp heq 1 1
        simp only [one_mul, mul_one] at h
        exact h.mp ht', fun ht => ⟨t, ht, rfl⟩⟩

/-! ### Boolean and finite closure properties -/

theorem IsRecognizable.empty (I : SimpleGraph α) : IsRecognizable I ∅ :=
  (isRecognizable_iff_isRegular_wordLanguage I ∅).mpr Cslib.Language.IsRegular.zero

theorem IsRecognizable.univ (I : SimpleGraph α) : IsRecognizable I Set.univ :=
  (isRecognizable_iff_isRegular_wordLanguage I Set.univ).mpr Cslib.Language.IsRegular.top

theorem IsRecognizable.compl {I : SimpleGraph α} {T : Set (Trace I)}
    (h : IsRecognizable I T) : IsRecognizable I Tᶜ :=
  (isRecognizable_iff_isRegular_wordLanguage I _).mpr
    ((isRecognizable_iff_isRegular_wordLanguage I _).mp h).compl

theorem IsRecognizable.union {I : SimpleGraph α} {T₁ T₂ : Set (Trace I)}
    (h₁ : IsRecognizable I T₁) (h₂ : IsRecognizable I T₂) : IsRecognizable I (T₁ ∪ T₂) :=
  (isRecognizable_iff_isRegular_wordLanguage I _).mpr <|
    ((isRecognizable_iff_isRegular_wordLanguage I _).mp h₁).add
      ((isRecognizable_iff_isRegular_wordLanguage I _).mp h₂)

theorem IsRecognizable.inter {I : SimpleGraph α} {T₁ T₂ : Set (Trace I)}
    (h₁ : IsRecognizable I T₁) (h₂ : IsRecognizable I T₂) : IsRecognizable I (T₁ ∩ T₂) :=
  (isRecognizable_iff_isRegular_wordLanguage I _).mpr <|
    ((isRecognizable_iff_isRegular_wordLanguage I _).mp h₁).inf
      ((isRecognizable_iff_isRegular_wordLanguage I _).mp h₂)

theorem IsRecognizable.singleton (I : SimpleGraph α) (t : Trace I) : IsRecognizable I {t} :=
  (isRecognizable_iff_isRegular_wordLanguage I _).mpr
    (Cslib.Language.IsRegular.of_finite (finite_fiber_ofList I t))

theorem IsRecognizable.of_finite {I : SimpleGraph α} {T : Set (Trace I)} (h : T.Finite) :
    IsRecognizable I T := by
  induction T, h using Set.Finite.induction_on with
  | empty => exact IsRecognizable.empty I
  | insert _ _ ih => exact Set.insert_eq _ _ ▸ (IsRecognizable.singleton I _).union ih

/-! ### Concatenation closure via Levi's lemma -/

private def splitProfile {I : SimpleGraph α} {M₁ M₂ : Type} [Monoid M₁] [Monoid M₂]
    (h₁ : Trace I →* M₁) (h₂ : Trace I →* M₂) (t : Trace I) :
    Set (M₁ × Set α × M₂ × Set α) :=
  {p | ∃ x y : Trace I, x * y = t ∧ p = (h₁ x, x.alphabet, h₂ y, y.alphabet)}

private def profMul (I : SimpleGraph α) {M₁ M₂ : Type} [Monoid M₁] [Monoid M₂]
    (S₁ S₂ : Set (M₁ × Set α × M₂ × Set α)) : Set (M₁ × Set α × M₂ × Set α) :=
  {p | ∃ a ∈ S₁, ∃ b ∈ S₂, (∀ x ∈ b.2.1, ∀ y ∈ a.2.2.2, I.Adj x y) ∧
    p = (a.1 * b.1, a.2.1 ∪ b.2.1, a.2.2.1 * b.2.2.1, a.2.2.2 ∪ b.2.2.2)}

private theorem splitProfile_mul {I : SimpleGraph α} {M₁ M₂ : Type} [Monoid M₁] [Monoid M₂]
    (h₁ : Trace I →* M₁) (h₂ : Trace I →* M₂) (t₁ t₂ : Trace I) :
    splitProfile h₁ h₂ (t₁ * t₂) = profMul I (splitProfile h₁ h₂ t₁) (splitProfile h₁ h₂ t₂) := by
  ext p
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    obtain ⟨u, r, s, v, rfl, rfl, ht₁, ht₂, hrs⟩ := mul_eq_mul_iff.mp hxy
    exact ⟨_, ⟨u, s, ht₁.symm, rfl⟩, _, ⟨r, v, ht₂.symm, rfl⟩, hrs,
      by simp only [map_mul, alphabet_mul]⟩
  · rintro ⟨_, ⟨u, s, ht₁, rfl⟩, _, ⟨r, v, ht₂, rfl⟩, hRS, rfl⟩
    exact ⟨u * r, s * v, mul_eq_mul_iff.mpr ⟨u, r, s, v, rfl, rfl, ht₁.symm, ht₂.symm, hRS⟩,
      by simp only [map_mul, alphabet_mul]⟩

/-- **Fliess / Cori–Perrin product closure theorem** [CoriPerrin1985; DiekertMetivier1997]:
over a finite alphabet, the concatenation `T₁ * T₂` of two recognizable trace languages is
recognizable. -/
theorem IsRecognizable.mul [Finite α] {I : SimpleGraph α} {T₁ T₂ : Set (Trace I)}
    (h₁ : IsRecognizable I T₁) (h₂ : IsRecognizable I T₂) : IsRecognizable I (T₁ * T₂) := by
  obtain ⟨M₁, _, _, f₁, P₁, rfl⟩ := h₁
  obtain ⟨M₂, _, _, f₂, P₂, rfl⟩ := h₂
  let c : Con (Trace I) :=
    { r := fun t₁ t₂ => splitProfile f₁ f₂ t₁ = splitProfile f₁ f₂ t₂
      iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
      mul' := fun h1 h2 => by rw [splitProfile_mul, splitProfile_mul, h1, h2] }
  let liftProf := Quotient.lift (splitProfile f₁ f₂) fun _ _ (h : c _ _) => h
  have : Finite c.Quotient := Finite.of_injective liftProf fun a b hab =>
    Quotient.inductionOn₂ a b (fun _ _ h => Quotient.sound h) hab
  refine isRecognizable_of_finite_monoid c.mk'
    {q | ∃ p ∈ liftProf q, p.1 ∈ P₁ ∧ p.2.2.1 ∈ P₂} (Set.ext fun t => ?_)
  refine ⟨?_, fun ht => ?_⟩
  · rintro ⟨_, ⟨x, y, hxy, rfl⟩, hm₁, hm₂⟩
    exact hxy ▸ Set.mul_mem_mul hm₁ hm₂
  · obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp ht
    exact ⟨_, ⟨x, y, rfl, rfl⟩, hx, hy⟩

private theorem isRecognizable_single_letter_pred (I : SimpleGraph α) (p : α → Bool) :
    IsRecognizable I {t | ∃ a, p a = true ∧ t = Trace.of I a} := by
  rw [isRecognizable_iff_isRegular_wordLanguage]
  let h : _root_.Language.Hom α Bool := _root_.Language.Hom.lift fun a => [p a]
  have hsingle : ∀ {w : List α} {a : α}, Trace.ofList I w = Trace.of I a ↔ w = [a] :=
    ⟨fun hw => List.perm_singleton.mp (perm_of_ofList_eq (hw.trans (ofList_singleton _).symm)),
      fun hw => hw ▸ ofList_singleton _⟩
  have heq : wordLanguage I {t | ∃ a, p a = true ∧ t = Trace.of I a} =
      ({[true]} : _root_.Language Bool).preimage h := by
    ext w
    change (∃ a, p a = true ∧ Trace.ofList I w = Trace.of I a) ↔
      w.flatMap (fun a => [p a]) = [true]
    simp only [hsingle]
    cases w with
    | nil => simp
    | cons a w => cases w <;> simp
  exact heq ▸ Cslib.Language.IsRegular.preimage h (Cslib.Language.IsRegular.singleton [true])

/-- Finiteness of the alphabet is essential in `IsRecognizable.mul`: over `ℕ ⊕ ℕ` where `inl n`
and `inr m` commute whenever `n ≠ m`, the singleton-letter sets `T₁ = {inl n}` and
`T₂ = {inr m}` are both recognizable, yet `T₁ * T₂` is not recognizable. -/
theorem exists_not_isRecognizable_mul_infinite :
    ∃ (I : SimpleGraph (ℕ ⊕ ℕ)) (T₁ T₂ : Set (Trace I)),
      IsRecognizable I T₁ ∧ IsRecognizable I T₂ ∧ ¬ IsRecognizable I (T₁ * T₂) := by
  let I : SimpleGraph (ℕ ⊕ ℕ) :=
    SimpleGraph.fromRel fun a b =>
      (∃ n m, a = .inl n ∧ b = .inr m ∧ n ≠ m) ∨ (∃ n m, a = .inr m ∧ b = .inl n ∧ n ≠ m)
  let T₁ : Set (Trace I) := {t | ∃ a, a.isLeft = true ∧ t = Trace.of I a}
  let T₂ : Set (Trace I) := {t | ∃ a, a.isRight = true ∧ t = Trace.of I a}
  refine ⟨I, T₁, T₂, isRecognizable_single_letter_pred I Sum.isLeft,
    isRecognizable_single_letter_pred I Sum.isRight, ?_⟩
  rintro ⟨M, _, _, f, P, hfP⟩
  obtain ⟨m, n, hne, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => f (Trace.of I (.inr k)))
  have hmem_nn : Trace.of I (.inr n) * Trace.of I (.inl n) ∈ T₁ * T₂ := by
    have hmn : Trace.of I (.inr m) * Trace.of I (.inl n) ∈ T₁ * T₂ :=
      (commute_of I (show I.Adj (.inl n) (.inr m) by simp [I, Ne.symm hne])).eq ▸
        Set.mul_mem_mul ⟨.inl n, rfl, rfl⟩ ⟨.inr m, rfl, rfl⟩
    rw [← hfP] at hmn ⊢
    change f (Trace.of I (.inr n) * Trace.of I (.inl n)) ∈ P
    rwa [map_mul, ← heq, ← map_mul]
  obtain ⟨_, ⟨a, ha, rfl⟩, _, _, hkl⟩ := Set.mem_mul.mp hmem_nn
  cases a with
  | inr _ => cases ha
  | inl k =>
    have hadj : I.Adj (.inl k) (.inr n) :=
      adj_of_of_dvd_of_of_dvd ⟨_, hkl.symm⟩ (dvd_mul_right _ _) Sum.inl_ne_inr
    have hmem : Sum.inl k ∈ Trace.of I (.inr n) * Trace.of I (.inl n) :=
      hkl ▸ mem_mul.mpr (Or.inl (mem_of.mpr rfl))
    simp only [mem_mul, mem_of, Sum.inl.injEq, reduceCtorEq, false_or] at hmem
    subst hmem
    simp [I] at hadj

/-! ### Regularity of Cartier–Foata and lexicographic normal-form languages -/

/-- The language of all Cartier–Foata normal forms over the step alphabet `Trace.Step I`. -/
@[expose] def foataNFLanguage (I : SimpleGraph α) : _root_.Language (Step I) :=
  {steps | IsFoataNormalForm steps}

/-- The language of Cartier–Foata normal forms representing traces in `T`. -/
@[expose] def foataLanguage (I : SimpleGraph α) (T : Set (Trace I)) : _root_.Language (Step I) :=
  {steps | ∃ h : IsFoataNormalForm steps, (FoataNormalForm.mk steps h).toTrace ∈ T}

/-- Membership in `foataLanguage I T` characterizes the canonical Cartier–Foata normal forms
(`Trace.foataNormalForm`) of traces in `T`. -/
theorem mem_foataLanguage_iff_exists {I : SimpleGraph α} {T : Set (Trace I)}
    {steps : List (Step I)} :
    steps ∈ foataLanguage I T ↔ ∃ t ∈ T, t.foataNormalForm.steps = steps :=
  ⟨fun ⟨h, hm⟩ => ⟨_, hm, congrArg FoataNormalForm.steps (foataNormalForm_toTrace ⟨steps, h⟩)⟩,
    fun ⟨t, ht, hs⟩ => hs ▸ ⟨t.foataNormalForm.isFoata, by
      change t.foataNormalForm.toTrace ∈ T
      rwa [toTrace_foataNormalForm]⟩⟩

/-- The language of all lexicographic normal-form words over `(α, I)`. -/
@[expose] def lexNFLanguage (I : SimpleGraph α) [LinearOrder α] : _root_.Language α :=
  {w | IsLexNormalForm I w}

/-- The language of lexicographic normal-form words representing traces in `T`. -/
@[expose] def lexLanguage (I : SimpleGraph α) [LinearOrder α] (T : Set (Trace I)) :
    _root_.Language α :=
  {w | IsLexNormalForm I w ∧ Trace.ofList I w ∈ T}

/-- Membership in `lexLanguage I T` characterizes the canonical lexicographic normal forms
(`Trace.lexNormalForm`) of traces in `T`. -/
theorem mem_lexLanguage_iff_exists {I : SimpleGraph α} [LinearOrder α] {T : Set (Trace I)}
    {w : List α} :
    w ∈ lexLanguage I T ↔ ∃ t ∈ T, lexNormalForm I t = w :=
  ⟨fun ⟨h, hm⟩ => ⟨Trace.ofList I w, hm, lexNormalForm_ofList_of_isLexNormalForm h⟩,
    fun ⟨t, ht, hw⟩ =>
      hw ▸ ⟨isLexNormalForm_lexNormalForm I t, by simpa only [ofList_lexNormalForm] using ht⟩⟩

private theorem mem_top_mul_mul_top {β : Type u} {L : _root_.Language β} {w : List β} :
    w ∈ (⊤ : _root_.Language β) * L * (⊤ : _root_.Language β) ↔
      ∃ p y q, y ∈ L ∧ w = p ++ y ++ q := by
  simp only [_root_.Language.mem_mul]
  exact ⟨fun ⟨_, ⟨p, _, y, hy, rfl⟩, q, _, hw⟩ => ⟨p, y, q, hy, hw.symm⟩,
    fun ⟨p, y, q, hy, hw⟩ => ⟨p ++ y, ⟨p, trivial, y, hy, rfl⟩, q, trivial, hw.symm⟩⟩

/-- Over a finite linearly ordered alphabet, `lexNFLanguage I` is star-free
[DiekertMetivier1997]. -/
theorem isStarFree_lexNFLanguage [Finite α] [LinearOrder α] (I : SimpleGraph α) :
    Cslib.Language.IsStarFree (lexNFLanguage I) := by
  classical
  let ind (a : α) : _root_.Language α := {y | ∀ c ∈ y, I.Adj a c}
  let bad (p : {p : α × α // p.1 < p.2 ∧ I.Adj p.1 p.2}) : _root_.Language α :=
    (⊤ : _root_.Language α) *
      (({[p.val.2]} : _root_.Language α) * ind p.val.1 * ({[p.val.1]} : _root_.Language α)) *
      (⊤ : _root_.Language α)
  suffices lexNFLanguage I = (⨆ p, bad p)ᶜ from
    this ▸ .compl (.iSup fun p =>
      ((Cslib.Language.IsStarFree.top.mul
        (((Cslib.Language.IsStarFree.char p.val.2).mul
          (Cslib.Language.IsStarFree.setOf_forall_mem _)).mul
            (Cslib.Language.IsStarFree.char p.val.1))).mul Cslib.Language.IsStarFree.top))
  ext w
  change IsLexNormalForm I w ↔ ¬ w ∈ ⨆ p, bad p
  rw [_root_.Language.mem_iSup, IsLexNormalForm]
  constructor
  · rintro h ⟨⟨⟨a, b⟩, hab, hadj⟩, hmem⟩
    obtain ⟨p, mid, q, hmid, rfl⟩ := mem_top_mul_mul_top.mp hmem
    obtain ⟨_, ⟨_, rfl : _ = [b], y, hy, rfl⟩, _, rfl : _ = [a], rfl⟩ :=
      _root_.Language.mem_mul.mp hmid
    exact h p y q a b (by simp only [List.append_assoc, List.cons_append, List.nil_append])
      hab hadj hy
  · intro h p y q a b hw hab hadj hy
    exact h ⟨⟨(a, b), hab, hadj⟩, mem_top_mul_mul_top.mpr ⟨p, b :: y ++ [a], q,
      ⟨[b] ++ y, ⟨[b], rfl, y, hy, rfl⟩, [a], rfl, rfl⟩, by simpa [List.append_assoc] using hw⟩⟩

/-- If a trace language `T` over a finite linearly ordered alphabet is recognizable, its language
of lexicographic normal forms is regular [DiekertMetivier1997]. -/
theorem IsRecognizable.isRegular_lexLanguage [Finite α] [LinearOrder α] {I : SimpleGraph α}
    {T : Set (Trace I)} (h : IsRecognizable I T) : (lexLanguage I T).IsRegular :=
  (isStarFree_lexNFLanguage I).isRegular.inf
    ((isRecognizable_iff_isRegular_wordLanguage I T).mp h)

/-- Over a finite alphabet, the language of Cartier–Foata normal forms over the finite step
alphabet `Trace.Step I` is star-free [DiekertMetivier1997]. -/
theorem isStarFree_foataNFLanguage [Finite α] (I : SimpleGraph α) :
    Cslib.Language.IsStarFree (foataNFLanguage I) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have : Finite (Step I) := Finite.of_injective Step.letters fun _ _ => Step.ext
  let bad (p : {p : Step I × Step I // ¬ Step.FoataLinked p.1 p.2}) : _root_.Language (Step I) :=
    (⊤ : _root_.Language (Step I)) *
      (({[p.val.1]} : _root_.Language (Step I)) * ({[p.val.2]} : _root_.Language (Step I))) *
      (⊤ : _root_.Language (Step I))
  suffices foataNFLanguage I = (⨆ p, bad p)ᶜ from
    this ▸ .compl (.iSup fun p =>
      (Cslib.Language.IsStarFree.top.mul
        ((Cslib.Language.IsStarFree.char p.val.1).mul (Cslib.Language.IsStarFree.char p.val.2))).mul
          Cslib.Language.IsStarFree.top)
  ext steps
  change IsFoataNormalForm steps ↔ ¬ steps ∈ ⨆ p, bad p
  rw [_root_.Language.mem_iSup, IsFoataNormalForm, List.isChain_iff_getElem]
  constructor
  · rintro h ⟨⟨⟨s₁, s₂⟩, hnot⟩, hmem⟩
    obtain ⟨p, _, q, hmid, rfl⟩ := mem_top_mul_mul_top.mp hmem
    obtain ⟨_, rfl : _ = [s₁], _, rfl : _ = [s₂], rfl⟩ := _root_.Language.mem_mul.mp hmid
    exact hnot (by simpa [List.append_assoc, Nat.add_sub_cancel_left] using h p.length (by simp))
  · intro h i hi
    by_contra hlink
    exact h ⟨⟨(steps[i], steps[i + 1]), hlink⟩, mem_top_mul_mul_top.mpr
      ⟨steps.take i, [steps[i], steps[i + 1]], steps.drop (i + 2),
        ⟨[steps[i]], rfl, [steps[i + 1]], rfl, rfl⟩, by simp [List.append_assoc]⟩⟩

/-- If a trace language `T` over a finite alphabet is recognizable, its language of Cartier–Foata
normal forms is regular [DiekertMetivier1997]. -/
theorem IsRecognizable.isRegular_foataLanguage [Finite α] {I : SimpleGraph α}
    {T : Set (Trace I)} (h : IsRecognizable I T) : (foataLanguage I T).IsRegular := by
  let stepHom : _root_.Language.Hom (Step I) α :=
    _root_.Language.Hom.lift fun s => (ofList_surjective I s.toTrace).choose
  have hstepHom (steps : List (Step I)) :
      Trace.ofList I (stepHom steps) = (steps.map Step.toTrace).prod := by
    induction steps with
    | nil => simp [stepHom]
    | cons s steps ih =>
      rw [_root_.Language.Hom.map_cons, ofList_append, ih, List.map_cons, List.prod_cons,
        show Trace.ofList I (stepHom [s]) = s.toTrace by
          simpa [stepHom, _root_.Language.Hom.lift_eq_flatMap] using
            (ofList_surjective I s.toTrace).choose_spec]
  have heq : foataLanguage I T = foataNFLanguage I ⊓ (wordLanguage I T).preimage stepHom :=
    Set.ext fun steps => by
      change (∃ h : IsFoataNormalForm steps, (FoataNormalForm.mk steps h).toTrace ∈ T) ↔
        IsFoataNormalForm steps ∧ Trace.ofList I (stepHom steps) ∈ T
      simp only [FoataNormalForm.toTrace_mk, hstepHom, exists_prop]
  exact heq ▸ (isStarFree_foataNFLanguage I).isRegular.inf
    (Cslib.Language.IsRegular.preimage stepHom
      ((isRecognizable_iff_isRegular_wordLanguage I T).mp h))

/-! ### Métivier's connectedness characterization of cyclic trace languages -/

/-- A trace `t` is connected if the dependence graph `Iᶜ` induced on its occurring alphabet
`t.alphabet` is connected [Metivier1988; DiekertMetivier1997]. -/
@[expose] def IsConnectedTrace (I : SimpleGraph α) (t : Trace I) : Prop :=
  (Iᶜ.induce t.alphabet).Connected

/-- Every non-identity disconnected trace factors into two non-identity mutually independent
traces [DiekertMetivier1997]. -/
theorem exists_mul_comm_of_not_connected {I : SimpleGraph α} {t : Trace I}
    (hne : t ≠ 1) (hnc : ¬ IsConnectedTrace I t) :
    ∃ x y : Trace I, x ≠ 1 ∧ y ≠ 1 ∧ t = x * y ∧ Trace.Indep x y := by
  classical
  have : Nonempty t.alphabet :=
    (Set.ne_empty_iff_nonempty.mp (mt alphabet_eq_empty_iff.mp hne)).to_subtype
  obtain ⟨u, v, huv⟩ : ∃ u v : t.alphabet, ¬ (Iᶜ.induce t.alphabet).Reachable u v := by
    simpa [SimpleGraph.Preconnected] using fun hp => hnc ⟨hp⟩
  let P (a : α) : Prop := ∃ ha : a ∈ t.alphabet, (Iᶜ.induce t.alphabet).Reachable u ⟨a, ha⟩
  have hsplit : ∀ a ∈ t.alphabet, ∀ b ∈ t.alphabet, P a → ¬ P b → I.Adj a b :=
    fun a ha b hb ⟨_, hr⟩ hnb => by_contra fun hdep =>
      hnb ⟨hb, hr.trans (SimpleGraph.Adj.reachable
        (show (Iᶜ.induce _).Adj ⟨a, ha⟩ ⟨b, hb⟩ from
          ⟨fun (h : a = b) => hnb (h ▸ ⟨ha, hr⟩), hdep⟩))⟩
  obtain ⟨w, rfl⟩ := ofList_surjective I t
  have hfac : ∀ l : List α, (∀ a ∈ l, a ∈ w) →
      Trace.ofList I l = Trace.ofList I (l.filter fun a => decide (P a)) *
        Trace.ofList I (l.filter fun a => decide (¬ P a)) := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [ofList_cons, ih fun b hb => hl b (List.mem_cons_of_mem a hb), List.filter_cons,
        List.filter_cons]
      by_cases ha : P a
      · simp [ha, mul_assoc]
      · have hcomm : Commute (Trace.ofList I (l.filter fun b => decide (P b))) (Trace.of I a) :=
          commute_ofList_of fun b hb =>
            let ⟨hbl, hPb⟩ := List.mem_filter.mp hb
            hsplit b ((mem_ofList (I := I)).mpr (hl b (List.mem_cons_of_mem a hbl)))
              a ((mem_ofList (I := I)).mpr (hl a List.mem_cons_self)) (of_decide_eq_true hPb) ha
        simp [ha, ← mul_assoc, hcomm.eq]
  refine ⟨Trace.ofList I (w.filter fun a => decide (P a)),
    Trace.ofList I (w.filter fun a => decide (¬ P a)),
    fun h1 => notMem_one u.val <| h1 ▸ show u.val ∈ Trace.ofList I _ by
      simp [P, (mem_ofList (I := I)).mp u.prop],
    fun h1 => notMem_one v.val <| h1 ▸ show v.val ∈ Trace.ofList I _ by
      simp [P, (mem_ofList (I := I)).mp v.prop, huv],
    hfac w fun _ => id, fun a ha b hb => ?_⟩
  simp only [mem_ofList, List.mem_filter, decide_eq_true_eq] at ha hb
  exact hsplit a ((mem_ofList (I := I)).mpr ha.1) b ((mem_ofList (I := I)).mpr hb.1) ha.2 hb.2

/-- **Métivier's lemma** (positive direction) [Metivier1988; DiekertMetivier1997]: if a trace `t`
is connected in `Iᶜ`, then the cyclic trace language `{t ^ n | n : ℕ}` is recognizable, over an
arbitrary (possibly infinite) alphabet. -/
theorem IsConnectedTrace.isRecognizable_powers {I : SimpleGraph α} {t : Trace I}
    (hconn : IsConnectedTrace I t) : IsRecognizable I (Set.range (t ^ ·)) := by
  classical
  rw [isRecognizable_iff_isRegular_wordLanguage]
  obtain ⟨wt, rfl⟩ := ofList_surjective I t
  let J := {p : α × α // p.1 ∈ wt ∧ p.2 ∈ wt ∧ ¬ I.Adj p.1 p.2}
  have : Finite J := ((wt.finite_toSet.prod wt.finite_toSet).subset
    (t := {p : α × α | p.1 ∈ wt ∧ p.2 ∈ wt ∧ ¬ I.Adj p.1 p.2})
      fun _ hp => ⟨hp.1, hp.2.1⟩).to_subtype
  let pairHom (a b : α) : _root_.Language.Hom α α :=
    _root_.Language.Hom.lift fun x => if x = a ∨ x = b then [x] else []
  have hpairHom (a b : α) (w : List α) :
      pairHom a b w = w.filter (fun x => decide (x = a ∨ x = b)) := by
    induction w with
    | nil => rfl
    | cons x w ih =>
      rw [_root_.Language.Hom.map_cons, ih, List.filter_cons]
      by_cases hx : x = a ∨ x = b <;> simp [pairHom, _root_.Language.Hom.lift_eq_flatMap, hx]
  have hpow (n : ℕ) : Trace.ofList I (List.replicate n wt).flatten = (Trace.ofList I wt) ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.replicate_succ, List.flatten_cons, ofList_append, ih, pow_succ']
  suffices wordLanguage I (Set.range ((Trace.ofList I wt) ^ ·)) =
      ({w : List α | ∀ x ∈ w, x ∈ wt} : _root_.Language α) ⊓
        ({w : List α | ∀ p : J, w ∈ ({wt.filter (fun x => decide (x = p.val.1 ∨ x = p.val.2))} :
          _root_.Language α)∗.preimage (pairHom p.val.1 p.val.2)} : _root_.Language α) from
    this ▸ Cslib.Language.IsRegular.inf (Cslib.Language.IsRegular.setOf_forall_mem _)
      (Cslib.Language.IsRegular.setOf_forall fun p =>
        Cslib.Language.IsRegular.preimage (pairHom p.val.1 p.val.2)
          (Cslib.Language.IsRegular.kstar (Cslib.Language.IsRegular.singleton _)))
  ext w
  change (∃ n : ℕ, (Trace.ofList I wt) ^ n = Trace.ofList I w) ↔
    (∀ x ∈ w, x ∈ wt) ∧ ∀ p : J, pairHom p.val.1 p.val.2 w ∈
      ({wt.filter (fun x => decide (x = p.val.1 ∨ x = p.val.2))} : _root_.Language α)∗
  simp only [hpairHom, mem_kstar_singleton_iff]
  refine ⟨fun ⟨n, hn⟩ => ⟨fun x hx => ?_, fun p => ⟨n, ?_⟩⟩, fun ⟨hall, hproj⟩ => ?_⟩
  · obtain ⟨_, hl, hxl⟩ :=
      List.mem_flatten.mp ((perm_of_ofList_eq ((hpow n).trans hn)).mem_iff.mpr hx)
    exact List.eq_of_mem_replicate hl ▸ hxl
  · rw [← List.map_replicate, ← List.filter_flatten]
    exact ofList_eq_iff_filter_pair.mp ((hpow n).trans hn).symm _ _ p.property.2.2
  · obtain ⟨a₀, ha₀⟩ := hconn.nonempty
    have ha₀' : a₀ ∈ wt := (mem_ofList (I := I)).mp ha₀
    have hcnt {a b c : α} {k : ℕ}
        (hk : w.filter (fun x => decide (x = a ∨ x = b)) =
          (List.replicate k (wt.filter (fun x => decide (x = a ∨ x = b)))).flatten)
        (hc : c = a ∨ c = b) : w.count c = k * wt.count c := by
      simpa only [List.count_filter (p := fun x => decide (x = a ∨ x = b)) (decide_eq_true hc),
        List.count_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul] using
        congrArg (List.count c) hk
    obtain ⟨n, hn⟩ := hproj ⟨(a₀, a₀), ha₀', ha₀', I.loopless.irrefl a₀⟩
    have hwalk : ∀ {u v : (Trace.ofList I wt).alphabet},
        (Iᶜ.induce (Trace.ofList I wt).alphabet).Walk u v →
        w.count u.val = n * wt.count u.val → w.count v.val = n * wt.count v.val := fun walk => by
      induction walk with
      | nil => exact id
      | @cons x y _ hadj _ ih =>
        intro hux
        have hx : x.val ∈ wt := (mem_ofList (I := I)).mp x.prop
        obtain ⟨k, hk⟩ := hproj ⟨(x.val, y.val), hx, (mem_ofList (I := I)).mp y.prop, hadj.2⟩
        exact ih ((Nat.eq_of_mul_eq_mul_right (List.count_pos_iff.mpr hx)
          ((hcnt hk (.inl rfl)).symm.trans hux)) ▸ hcnt hk (.inr rfl))
    have hJ (a b : α) (ha : a ∈ wt) (hb : b ∈ wt) (hdep : ¬ I.Adj a b) :
        w.filter (fun x => decide (x = a ∨ x = b)) =
          (List.replicate n (wt.filter (fun x => decide (x = a ∨ x = b)))).flatten := by
      obtain ⟨walk⟩ := hconn.preconnected ⟨a₀, ha₀⟩ ⟨a, (mem_ofList (I := I)).mpr ha⟩
      obtain ⟨k, hk⟩ := hproj ⟨(a, b), ha, hb, hdep⟩
      exact (Nat.eq_of_mul_eq_mul_right (List.count_pos_iff.mpr ha)
        ((hcnt hk (.inl rfl)).symm.trans (hwalk walk (hcnt hn (.inl rfl))))) ▸ hk
    cases n with
    | zero =>
      have hw : w = [] := List.eq_nil_iff_forall_not_mem.mpr fun a ha => by
        have := congrArg (a ∈ ·) (hJ a a (hall a ha) (hall a ha) (I.loopless.irrefl a))
        simp [ha] at this
      exact ⟨0, by simp [hw]⟩
    | succ m =>
      refine ⟨m + 1, (hpow (m + 1)).symm.trans ((wordEquivBool_eq_true_iff I _ w).mp ?_)⟩
      simp only [wordEquivBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_flatten, List.mem_replicate]
      refine ⟨fun c hc => ⟨wt, ⟨Nat.succ_ne_zero m, rfl⟩, hall c hc⟩,
        fun a ⟨_, ⟨_, rfl⟩, ha⟩ b ⟨_, ⟨_, rfl⟩, hb⟩ => ?_⟩
      split_ifs with hab
      · rfl
      · exact decide_eq_true <| by
          simpa only [List.filter_flatten, List.map_replicate] using (hJ a b ha hb hab).symm

/-- **Métivier's cyclic-star characterization** [Metivier1988; DiekertMetivier1997]:
over an arbitrary (possibly infinite) alphabet, the cyclic trace language `Set.range (t ^ ·)` is
recognizable if and only if `t = 1` or `t` is connected in the dependence graph `Iᶜ`. -/
theorem isRecognizable_powers_iff (I : SimpleGraph α) (t : Trace I) :
    IsRecognizable I (Set.range (t ^ ·)) ↔ t = 1 ∨ IsConnectedTrace I t := by
  classical
  refine ⟨fun hrec => ?_, fun h => h.elim (fun h1 => h1 ▸
    (Set.ext fun _ => by simp : Set.range ((1 : Trace I) ^ ·) = {1}) ▸
      IsRecognizable.singleton I 1) IsConnectedTrace.isRecognizable_powers⟩
  by_cases ht1 : t = 1
  · exact Or.inl ht1
  · refine Or.inr (by_contra fun hnc => ?_)
    obtain ⟨x, y, hx, hy, hxy, hind⟩ := exists_mul_comm_of_not_connected ht1 hnc
    obtain ⟨M, _, _, f, P, hfP⟩ := hrec
    obtain ⟨m, n, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => f (x ^ k))
    obtain ⟨k, hk⟩ : x ^ m * y ^ n ∈ Set.range (t ^ ·) := by
      rw [← hfP]
      change f (x ^ m * y ^ n) ∈ P
      rw [map_mul, heq, ← map_mul, ← hind.commute.mul_pow, ← hxy, ← Set.mem_preimage, hfP]
      exact ⟨n, rfl⟩
    dsimp only at hk
    rw [hxy, hind.commute.mul_pow] at hk
    obtain ⟨a, ha⟩ := Set.ne_empty_iff_nonempty.mp (mt alphabet_eq_empty_iff.mp hx)
    obtain ⟨b, hb⟩ := Set.ne_empty_iff_nonempty.mp (mt alphabet_eq_empty_iff.mp hy)
    have hca : y.count a = 0 := Nat.eq_zero_of_not_pos fun h =>
      I.loopless.irrefl a (hind a ha a (mem_iff_count_pos.mpr h))
    have hcb : x.count b = 0 := Nat.eq_zero_of_not_pos fun h =>
      I.loopless.irrefl b (hind b (mem_iff_count_pos.mpr h) b hb)
    have hka : k * x.count a = m * x.count a := by
      simpa only [count_mul, count_pow, hca, mul_zero, add_zero] using congrArg (Trace.count a) hk
    have hkb : k * y.count b = n * y.count b := by
      simpa only [count_mul, count_pow, hcb, mul_zero, zero_add] using congrArg (Trace.count b) hk
    exact hne ((Nat.eq_of_mul_eq_mul_right (mem_iff_count_pos.mp ha) hka).symm.trans
      (Nat.eq_of_mul_eq_mul_right (mem_iff_count_pos.mp hb) hkb))

/-- Failure of unconstrained Kleene star for recognizable trace languages [DiekertMetivier1997]:
whenever `a` and `b` are independent, `Set.range ((Trace.of I a * Trace.of I b) ^ ·)` is not
recognizable. -/
theorem not_isRecognizable_powers_of_adj {I : SimpleGraph α} {a b : α} (hab : I.Adj a b) :
    ¬ IsRecognizable I (Set.range ((Trace.of I a * Trace.of I b) ^ ·)) := by
  rw [isRecognizable_powers_iff]
  rintro (h1 | hconn)
  · exact absurd (congrArg Trace.length h1) (by simp)
  · obtain ⟨walk⟩ := hconn.preconnected ⟨a, by simp⟩ ⟨b, by simp⟩
    cases walk with
    | nil => exact hab.ne rfl
    | @cons _ y _ hadj _ =>
      rcases (by simpa using y.prop : y.val = b ∨ y.val = a) with hyb | hya
      · exact hadj.2 (by simpa [hyb] using hab)
      · exact hadj.1 (by simp [hya])

end Cslib.Language.Trace
