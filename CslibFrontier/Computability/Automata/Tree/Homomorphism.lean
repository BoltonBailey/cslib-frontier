/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.Tree.Basic
public import CslibFrontier.Computability.Automata.Tree.Term
public import CslibFrontier.Foundations.Relation.FiniteClosure
import CslibFrontier.Foundations.Order.FiniteFixedPoint
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases

/-!
# Tree Homomorphisms, ε-Transitions, and Decision Problems for Tree Automata

This module extends `CslibFrontier.Computability.Automata.Tree.Basic` and
`CslibFrontier.Computability.Automata.Tree.Term` with three foundational components of the theory
of regular tree languages [ComonEtAl2008, GecsegSteinby1997]:

* **Reachable states and decidability** (`TreeAutomaton.reachableStates`,
  `TreeAutomaton.mem_reachableStates_iff`, `TreeAutomaton.nonempty_language_iff`,
  `TreeAutomaton.instDecidableNonemptyLanguage`, `TreeAutomaton.instDecidableLanguageSubset`,
  `TreeAutomaton.instDecidableLanguageEq`): computable least fixed-point computation of reachable
  states of a bottom-up `TreeAutomaton` (via `OrderHom.iterate_card_bot_eq_lfp`), yielding
  decidable emptiness, inclusion, and language equivalence [ComonEtAl2008, §1.7; GecsegSteinby1997].
* **Bottom-up NFTA with ε-transitions** (`EpsNFTA`, `EpsNFTA.Reaches`, `EpsNFTA.epsClosure`,
  `EpsNFTA.toNFTA`, `isRegular_iff_exists_epsNFTA`): computable ε-closure elimination (via
  `Cslib.ForMathlib.Relation.reflTransGenFinset`) showing that ε-transitions do not increase the
  expressive power of bottom-up finite tree automata [ComonEtAl2008, §1.1; GecsegSteinby1997].
* **Tree homomorphisms** (`TreeHom`, `TreeHom.apply`, `TreeHom.IsLinear`, `TreeHom.ofRelabeling`):
  * **Inverse homomorphism closure** (`TreeAutomaton.preimageHom`, `IsRegular.preimage_treeHom`):
    the preimage of any regular tree language under an arbitrary (possibly non-linear or erasing)
    tree homomorphism is regular [ComonEtAl2008, Theorem 1.4.4; GecsegSteinby1997].
  * **Linear homomorphism closure** (`IsRegular.image_treeHom_of_isLinear`): the image of any
    regular tree language under a linear (possibly erasing or variable-only) tree homomorphism is
    regular [ComonEtAl2008, Theorem 1.4.3; GecsegSteinby1997].
  * **Non-closure under non-linear homomorphisms** (`exists_treeHom_isRegular_not_isRegular_image`):
    there exists a non-linear tree homomorphism mapping a regular tree language to a non-regular
    tree language [ComonEtAl2008, §1.4; GecsegSteinby1997].

## Main definitions

* `Cslib.Automata.Tree.TreeAutomaton.reachableStates`: computable finite set of states reachable on
  some ranked tree.
* `Cslib.Automata.Tree.EpsNFTA`, `Cslib.Automata.Tree.EpsNFTA.toNFTA`: bottom-up nondeterministic
  finite tree automata with ε-transitions and computable ε-elimination.
* `Cslib.Automata.Tree.TreeHom`, `Cslib.Automata.Tree.TreeHom.apply`,
  `Cslib.Automata.Tree.TreeHom.IsLinear`, `Cslib.Automata.Tree.TreeHom.ofRelabeling`: tree
  homomorphisms between finite ranked alphabets.
* `Cslib.Automata.Tree.TreeAutomaton.preimageHom`: bottom-up automaton recognizing the inverse
  homomorphic image of a deterministic tree automaton.

## Main results

* `Cslib.Automata.Tree.TreeAutomaton.mem_reachableStates_iff`,
  `Cslib.Automata.Tree.TreeAutomaton.nonempty_language_iff`: exact reachability and decidable
  emptiness characterization for bottom-up tree automata [ComonEtAl2008, §1.7].
* `Cslib.Automata.Tree.isRegular_iff_exists_epsNFTA`: equivalence of `EpsNFTA` and `TreeAutomaton`
  recognizability [ComonEtAl2008, §1.1].
* `Cslib.Automata.Tree.IsRegular.preimage_treeHom`: closure of regular tree languages under
  arbitrary inverse tree homomorphisms [ComonEtAl2008, Theorem 1.4.4; GecsegSteinby1997].
* `Cslib.Automata.Tree.IsRegular.image_treeHom_of_isLinear`: closure of regular tree languages
  under linear tree homomorphisms [ComonEtAl2008, Theorem 1.4.3; GecsegSteinby1997].
* `Cslib.Automata.Tree.exists_treeHom_isRegular_not_isRegular_image`: regular tree languages are not
  closed under arbitrary non-linear tree homomorphisms [ComonEtAl2008, §1.4; GecsegSteinby1997].

## References

* [H. Comon, M. Dauchet, R. Gilleron, F. Jacquemard, D. Lugiez, C. Löding, S. Tison, M. Tommasi,
  *Tree Automata Techniques and Applications*][ComonEtAl2008]
* [F. Gécseg, M. Steinby, *Tree Languages*, in *Handbook of Formal Languages, Volume 3: Beyond
  Words*][GecsegSteinby1997]
-/

public section

universe u v w

namespace Cslib.Automata.Tree

open Cslib.ForMathlib.Relation (reflTransGenFinset mem_reflTransGenFinset)

/-! ### Reachable States and Decidable Emptiness, Inclusion, and Equivalence -/

namespace TreeAutomaton

variable {A : RankedAlphabet.{u}}

/-- Computable finite set of states of a bottom-up `TreeAutomaton` reachable on at least one ranked
tree, computed by iterating the one-step bottom-up closure `Fintype.card M.State` times from `∅`
[ComonEtAl2008, §1.7]. -/
@[expose] def reachableStates (M : TreeAutomaton A) : Finset M.State :=
  (fun S : Finset M.State =>
    Finset.univ.biUnion fun f =>
      (Fintype.piFinset fun _ : Fin (A.rank f) => S).image (M.delta f))^[Fintype.card M.State] ∅

/-- A state belongs to `M.reachableStates` if and only if it is the evaluation of some ranked tree
[ComonEtAl2008, §1.7; GecsegSteinby1997]. -/
theorem mem_reachableStates_iff (M : TreeAutomaton A) (q : M.State) :
    q ∈ M.reachableStates ↔ ∃ t : RTree A, M.eval t = q := by
  let step : Finset M.State → Finset M.State := fun S =>
    Finset.univ.biUnion fun f =>
      (Fintype.piFinset fun _ : Fin (A.rank f) => S).image (M.delta f)
  let rule : Set M.State →o Set M.State :=
    { toFun S := {r | ∃ (f : A.Symbol) (qs : Fin (A.rank f) → M.State),
        (∀ i, qs i ∈ S) ∧ M.delta f qs = r}
      monotone' _ _ hS _ := fun ⟨f, qs, hqs, hq⟩ => ⟨f, qs, fun i => hS (hqs i), hq⟩ }
  have hcoe : Function.Semiconj (fun S : Finset M.State => (S : Set M.State)) step rule := by
    intro S
    ext r
    simp only [step, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, Fintype.mem_piFinset]
    rfl
  have hreach : (M.reachableStates : Set M.State) = rule.lfp := by
    simpa only [reachableStates, Finset.coe_empty, ← Set.bot_eq_empty,
      OrderHom.iterate_card_bot_eq_lfp] using hcoe.iterate_right (Fintype.card M.State) ∅
  have hlfp : rule.lfp = {r | ∃ t : RTree A, M.eval t = r} := by
    apply le_antisymm
    · refine OrderHom.lfp_le _ ?_
      rintro r ⟨f, qs, hqs, rfl⟩
      choose ts hts using hqs
      exact ⟨.node f ts, by simp only [eval_node, funext hts]⟩
    · rintro _ ⟨t, rfl⟩
      induction t with
      | node f children ih =>
        exact rule.map_lfp ▸ ⟨f, fun i => M.eval (children i), ih, rfl⟩
  rw [← Finset.mem_coe, hreach, hlfp]
  rfl

/-- **Emptiness characterization for bottom-up tree automata** [ComonEtAl2008, §1.7;
GecsegSteinby1997]: `M.language` is nonempty if and only if some accepting state is reachable. -/
theorem nonempty_language_iff (M : TreeAutomaton A) :
    M.language.Nonempty ↔ (M.reachableStates ∩ M.accept).Nonempty := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨M.eval t, Finset.mem_inter.mpr ⟨(M.mem_reachableStates_iff _).mpr ⟨t, rfl⟩, ht⟩⟩
  · rintro ⟨q, hq⟩
    rcases Finset.mem_inter.mp hq with ⟨hreach, hacc⟩
    rcases (M.mem_reachableStates_iff q).mp hreach with ⟨t, rfl⟩
    exact ⟨t, hacc⟩

/-- Emptiness of a deterministic bottom-up tree automaton's language is decidable. -/
instance instDecidableNonemptyLanguage (M : TreeAutomaton A) : Decidable M.language.Nonempty :=
  decidable_of_iff _ M.nonempty_language_iff.symm

/-- Inclusion `M₁.language ⊆ M₂.language` reduces to emptiness of `M₁.inter M₂.compl`. -/
theorem language_subset_iff (M₁ M₂ : TreeAutomaton A) :
    M₁.language ⊆ M₂.language ↔ ¬ (M₁.inter M₂.compl).language.Nonempty := by
  simp only [language_inter, language_compl, Set.Nonempty, Set.mem_inter_iff, Set.mem_compl_iff,
    not_exists, not_and, not_not, Set.subset_def]

/-- Language inclusion between deterministic bottom-up tree automata is decidable. -/
instance instDecidableLanguageSubset (M₁ M₂ : TreeAutomaton A) :
    Decidable (M₁.language ⊆ M₂.language) :=
  decidable_of_iff _ (M₁.language_subset_iff M₂).symm

/-- Language equivalence between deterministic bottom-up tree automata is decidable. -/
instance instDecidableLanguageEq (M₁ M₂ : TreeAutomaton A) :
    Decidable (M₁.language = M₂.language) :=
  decidable_of_iff (M₁.language ⊆ M₂.language ∧ M₂.language ⊆ M₁.language)
    ⟨fun ⟨h₁, h₂⟩ => Set.Subset.antisymm h₁ h₂, fun h => ⟨h.subset, h.superset⟩⟩

end TreeAutomaton

/-! ### Bottom-Up NFTA with ε-Transitions and ε-Elimination -/

/-- A bottom-up nondeterministic finite tree automaton with ε-transitions over a finite ranked
alphabet `A` [ComonEtAl2008, §1.1; GecsegSteinby1997]. -/
structure EpsNFTA (A : RankedAlphabet.{u}) : Type (max u 1) where
  /-- The finite type of automaton states. -/
  State : Type
  [fintypeState : Fintype State]
  [decEqState : DecidableEq State]
  /-- Symbol-consuming bottom-up transitions. -/
  delta : (f : A.Symbol) → (Fin (A.rank f) → State) → Finset State
  /-- Silent (ε) transitions from a state `q` to states in `eps q`. -/
  eps : State → Finset State
  /-- The set of accepting states. -/
  accept : Finset State

attribute [instance] EpsNFTA.fintypeState EpsNFTA.decEqState

namespace EpsNFTA

variable {A : RankedAlphabet.{u}}

/-- Inductive bottom-up run relation with ε-transitions: `E.Reaches t q` holds when `E` can reach
state `q` at the root of `t` using symbol transitions and finitely many ε-steps. -/
inductive Reaches (E : EpsNFTA A) : RTree A → E.State → Prop
  /-- Symbol transition at a node. -/
  | node (f : A.Symbol) (children : Fin (A.rank f) → RTree A) (qs : Fin (A.rank f) → E.State)
      (q : E.State) (hchildren : ∀ i, Reaches E (children i) (qs i)) (hstep : q ∈ E.delta f qs) :
      Reaches E (.node f children) q
  /-- Silent ε-step preserving the underlying tree. -/
  | eps (t : RTree A) (q q' : E.State) (h : Reaches E t q) (heps : q' ∈ E.eps q) :
      Reaches E t q'

/-- The tree language recognized by an `EpsNFTA`. -/
@[expose] def language (E : EpsNFTA A) : Set (RTree A) :=
  {t | ∃ q ∈ E.accept, E.Reaches t q}

/-- Membership in `E.language` unfolds to reaching some accepting state. -/
@[simp] theorem mem_language_iff (E : EpsNFTA A) (t : RTree A) :
    t ∈ E.language ↔ ∃ q ∈ E.accept, E.Reaches t q := Iff.rfl

/-- Computable ε-closure of a state `q`: the set of states reachable from `q` in zero or more
ε-steps, computed via `Cslib.ForMathlib.Relation.reflTransGenFinset`. -/
@[expose] def epsClosure (E : EpsNFTA A) (q : E.State) : Finset E.State :=
  Finset.univ.filter fun q' =>
    (q, q') ∈ reflTransGenFinset (fun x y => y ∈ E.eps x)

/-- `q' ∈ E.epsClosure q` holds if and only if `q'` is reachable from `q` by a finite chain of
ε-transitions. -/
theorem mem_epsClosure_iff (E : EpsNFTA A) (q q' : E.State) :
    q' ∈ E.epsClosure q ↔ Relation.ReflTransGen (fun x y => y ∈ E.eps x) q q' := by
  simp only [epsClosure, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_reflTransGenFinset]

/-- Computable ε-elimination converting an `EpsNFTA` into an equivalent ε-free `NFTA`
[ComonEtAl2008, §1.1]. -/
@[expose] def toNFTA (E : EpsNFTA A) : NFTA A where
  State := E.State
  delta f qs := (E.delta f qs).biUnion E.epsClosure
  accept := E.accept

private theorem reaches_of_reflTransGen (E : EpsNFTA A) {t : RTree A} {q q' : E.State}
    (hr : E.Reaches t q) (h : Relation.ReflTransGen (fun x y => y ∈ E.eps x) q q') :
    E.Reaches t q' := by
  induction h with
  | refl => exact hr
  | tail _ hstep ih => exact .eps t _ _ ih hstep

/-- Reachability in `E.toNFTA` coincides with reachability in `E`. -/
@[simp] theorem reaches_toNFTA_iff (E : EpsNFTA A) (t : RTree A) (q : E.State) :
    E.toNFTA.Reaches t q ↔ E.Reaches t q := by
  constructor
  · have aux : ∀ (s : RTree A) (r : E.toNFTA.State), E.toNFTA.Reaches s r → E.Reaches s r := by
      intro s r h
      induction h with
      | node f children qs r _ hstep ih =>
        let r' : E.State := r
        let qs' : Fin (A.rank f) → E.State := qs
        have hstep' : r' ∈ (E.delta f qs').biUnion E.epsClosure := hstep
        simp only [Finset.mem_biUnion, mem_epsClosure_iff] at hstep'
        rcases hstep' with ⟨q₀, hq₀, hrt⟩
        exact E.reaches_of_reflTransGen (.node f children qs' q₀ ih hq₀) hrt
    exact aux t q
  · intro h
    induction h with
    | node f children qs q _ hstep ih =>
      refine NFTA.Reaches.node (N := E.toNFTA) f children qs q ih ?_
      change q ∈ (E.delta f qs).biUnion E.epsClosure
      simp only [Finset.mem_biUnion, mem_epsClosure_iff]
      exact ⟨q, hstep, .refl⟩
    | eps t q q' _ heps ih =>
      have aux : ∀ (r : E.toNFTA.State), E.toNFTA.Reaches t r →
          r = q → E.toNFTA.Reaches t q' := by
        intro r hr hrq
        cases hr with
        | node f children qs _ hch hstep =>
          let r' : E.State := r
          let qs' : Fin (A.rank f) → E.State := qs
          have hrq' : r' = q := hrq
          subst hrq'
          have hstep' : r' ∈ (E.delta f qs').biUnion E.epsClosure := hstep
          simp only [Finset.mem_biUnion, mem_epsClosure_iff] at hstep'
          rcases hstep' with ⟨q₀, hq₀, hrt⟩
          refine NFTA.Reaches.node (N := E.toNFTA) f children qs q' hch ?_
          change q' ∈ (E.delta f qs').biUnion E.epsClosure
          simp only [Finset.mem_biUnion, mem_epsClosure_iff]
          exact ⟨q₀, hq₀, hrt.tail heps⟩
      exact aux q ih rfl

/-- `E.toNFTA` recognizes the same tree language as `E`. -/
@[simp] theorem language_toNFTA (E : EpsNFTA A) : E.toNFTA.language = E.language := by
  ext t
  exact ⟨fun ⟨q, hq, hr⟩ => ⟨q, hq, (E.reaches_toNFTA_iff t q).mp hr⟩,
    fun ⟨q, hq, hr⟩ => ⟨q, hq, (E.reaches_toNFTA_iff t q).mpr hr⟩⟩

end EpsNFTA

/-- **Equivalence of bottom-up tree automata with and without ε-transitions** [ComonEtAl2008, §1.1;
GecsegSteinby1997]: a tree language is regular if and only if it is recognized by some `EpsNFTA`. -/
theorem isRegular_iff_exists_epsNFTA {A : RankedAlphabet.{u}} (L : Set (RTree A)) :
    IsRegular L ↔ ∃ E : EpsNFTA A, E.language = L := by
  rw [isRegular_iff_exists_nfta]
  constructor
  · rintro ⟨N, rfl⟩
    let E : EpsNFTA A :=
      { State := N.State
        delta := N.delta
        eps := fun _ => ∅
        accept := N.accept }
    refine ⟨E, Set.ext fun t => ?_⟩
    have hreaches : ∀ (s : RTree A) (q : E.State), E.Reaches s q ↔ N.Reaches s q := by
      intro s q
      constructor
      · intro hr
        induction hr with
        | node f ch qs q _ hstep ih => exact .node f ch qs q ih hstep
        | eps _ _ _ _ heps => exact (Finset.notMem_empty _ heps).elim
      · intro hr
        have aux : ∀ (s' : RTree A) (q' : N.State), N.Reaches s' q' → E.Reaches s' q' := by
          intro s' q' hr'
          induction hr' with
          | node f ch qs q _ hstep ih => exact EpsNFTA.Reaches.node (E := E) f ch qs q ih hstep
        exact aux s q hr
    simp only [EpsNFTA.mem_language_iff, NFTA.mem_language_iff]
    exact ⟨fun ⟨q, hq, hr⟩ => ⟨q, hq, (hreaches t q).mp hr⟩,
      fun ⟨q, hq, hr⟩ => ⟨q, hq, (hreaches t q).mpr hr⟩⟩
  · rintro ⟨E, hE⟩
    exact ⟨E.toNFTA, E.language_toNFTA.trans hE⟩

/-! ### Tree Homomorphisms and Open Term Evaluation -/

/-- Bottom-up evaluation of an open term `u` by a deterministic tree automaton `M` given a state
assignment `ρ` at variables. -/
@[expose] def TreeAutomaton.evalTerm {A : RankedAlphabet.{u}} {α : Type v} (M : TreeAutomaton A) :
    RTreeTerm A α → (α → M.State) → M.State
  | .var x, ρ => ρ x
  | .node f children, ρ => M.delta f fun i => M.evalTerm (children i) ρ

/-- Evaluating a substituted open term equals evaluating the term with the evaluated child trees at
variables. -/
theorem TreeAutomaton.eval_substTerm {A : RankedAlphabet.{u}} {α : Type v} (M : TreeAutomaton A)
    (u : RTreeTerm A α) (σ : α → RTree A) :
    M.eval (u.subst σ) = M.evalTerm u (fun x => M.eval (σ x)) := by
  induction u with
  | var _ => rfl
  | node f children ih =>
    simp only [RTreeTerm.subst_node, eval_node, evalTerm]
    exact congrArg (M.delta f) (funext ih)

/-- A tree homomorphism from ranked alphabet `A` to ranked alphabet `B`, assigning to each symbol
`f` of `A` an open `B`-term over `Fin (A.rank f)` [ComonEtAl2008, §1.4; GecsegSteinby1997]. -/
structure TreeHom (A : RankedAlphabet.{u}) (B : RankedAlphabet.{v}) : Type (max u v) where
  /-- The image term `map f` for each symbol `f : A.Symbol`, with variables in `Fin (A.rank f)`.
  -/
  map (f : A.Symbol) : RTreeTerm B (Fin (A.rank f))

namespace TreeHom

variable {A : RankedAlphabet.{u}} {B : RankedAlphabet.{v}}

/-- Action of a tree homomorphism `h : TreeHom A B` on ground ranked trees. -/
@[expose] def apply (h : TreeHom A B) : RTree A → RTree B
  | .node f children => (h.map f).subst fun i => h.apply (children i)

/-- Unfolding lemma for `TreeHom.apply` on a node. -/
@[simp] theorem apply_node (h : TreeHom A B) (f : A.Symbol) (children : Fin (A.rank f) → RTree A) :
    h.apply (.node f children) = (h.map f).subst fun i => h.apply (children i) := rfl

/-- A tree homomorphism is *linear* if every defining term `h.map f` is linear (no variable is
duplicated) [ComonEtAl2008, §1.4; GecsegSteinby1997]. -/
@[expose] def IsLinear (h : TreeHom A B) : Prop :=
  ∀ f : A.Symbol, (h.map f).IsLinear

/-- Construct the alphabetic (rank-preserving relabeling / projection) tree homomorphism induced by
a symbol map `φ : A.Symbol → B.Symbol` preserving ranks. -/
@[expose] def ofRelabeling (φ : A.Symbol → B.Symbol) (hrank : ∀ f, B.rank (φ f) = A.rank f) :
    TreeHom A B where
  map f := .node (φ f) fun i => .var (Fin.cast (hrank f) i)

/-- Every rank-preserving relabeling (alphabetic projection) homomorphism is linear. -/
theorem isLinear_ofRelabeling (φ : A.Symbol → B.Symbol) (hrank : ∀ f, B.rank (φ f) = A.rank f) :
    (ofRelabeling φ hrank).IsLinear := by
  intro f
  refine .node (φ f) _ (fun _ => .var _) ?_
  intro i j hij x ⟨hi, hj⟩
  rw [RTreeTerm.occursIn_var_iff] at hi hj
  exact hij (Fin.ext (by simpa using congrArg Fin.val (hi.symm.trans hj)))

end TreeHom

/-! ### Closure Under Arbitrary Inverse Tree Homomorphisms -/

/-- Bottom-up deterministic tree automaton recognizing `h.apply ⁻¹' M.language` for any tree
homomorphism `h : TreeHom A B` [ComonEtAl2008, Theorem 1.4.4; GecsegSteinby1997]. -/
@[expose] def TreeAutomaton.preimageHom {A : RankedAlphabet.{u}} {B : RankedAlphabet.{v}}
    (M : TreeAutomaton B) (h : TreeHom A B) : TreeAutomaton A where
  State := M.State
  delta f qs := M.evalTerm (h.map f) qs
  accept := M.accept

/-- `M.preimageHom h` evaluates every tree `t` to `M.eval (h.apply t)`. -/
@[simp] theorem TreeAutomaton.eval_preimageHom {A : RankedAlphabet.{u}} {B : RankedAlphabet.{v}}
    (M : TreeAutomaton B) (h : TreeHom A B) (t : RTree A) :
    (M.preimageHom h).eval t = M.eval (h.apply t) := by
  induction t with
  | node f children ih =>
    simp only [eval_node, preimageHom, TreeHom.apply_node, eval_substTerm]
    exact congrArg (M.evalTerm (h.map f)) (funext ih)

/-- `M.preimageHom h` recognizes the exact inverse homomorphic image `h.apply ⁻¹' M.language`. -/
@[simp] theorem TreeAutomaton.language_preimageHom {A : RankedAlphabet.{u}} {B : RankedAlphabet.{v}}
    (M : TreeAutomaton B) (h : TreeHom A B) :
    (M.preimageHom h).language = h.apply ⁻¹' M.language := by
  ext t
  simp only [Set.mem_preimage, mem_language_iff, eval_preimageHom]
  rfl

/-- **Closure of regular tree languages under inverse tree homomorphisms**
[ComonEtAl2008, Theorem 1.4.4; GecsegSteinby1997]: for any tree homomorphism `h : TreeHom A B`
(possibly non-linear or erasing) and any regular tree language `L` over `B`, the preimage
`h.apply ⁻¹' L` is regular over `A`. -/
theorem IsRegular.preimage_treeHom {A : RankedAlphabet.{u}} {B : RankedAlphabet.{v}}
    (h : TreeHom A B) {L : Set (RTree B)} (hL : IsRegular L) :
    IsRegular (h.apply ⁻¹' L) := by
  rcases hL with ⟨M, rfl⟩
  exact ⟨M.preimageHom h, M.language_preimageHom h⟩

/-! ### Closure Under Linear Tree Homomorphisms -/

section LinearImage

/-- Universe-0 type of syntactic positions in an open term `u`. -/
private def TermPos {B : RankedAlphabet.{v}} {α : Type w} : RTreeTerm B α → Type
  | .var _ => Unit
  | .node _ ch => Option ((i : Fin _) × TermPos (ch i))

@[instance_reducible]
private def TermPos.instDecidableEq {B : RankedAlphabet.{v}} {α : Type w} :
    (u : RTreeTerm B α) → DecidableEq (TermPos u)
  | .var _ => inferInstanceAs (DecidableEq Unit)
  | .node _ ch =>
      letI := fun i => TermPos.instDecidableEq (ch i)
      inferInstanceAs (DecidableEq (Option ((i : Fin _) × TermPos (ch i))))

@[instance_reducible]
private def TermPos.instFintype {B : RankedAlphabet.{v}} {α : Type w} :
    (u : RTreeTerm B α) → Fintype (TermPos u)
  | .var _ => inferInstanceAs (Fintype Unit)
  | .node _ ch =>
      letI := fun i => TermPos.instFintype (ch i)
      inferInstanceAs (Fintype (Option ((i : Fin _) × TermPos (ch i))))

attribute [local instance] TermPos.instDecidableEq TermPos.instFintype

private def TermPos.root {B : RankedAlphabet.{v}} {α : Type w} :
    (u : RTreeTerm B α) → TermPos u
  | .var _ => ()
  | .node _ _ => none

private def TermPos.subterm {B : RankedAlphabet.{v}} {α : Type w} :
    (u : RTreeTerm B α) → TermPos u → RTreeTerm B α
  | .var x, () => .var x
  | .node f ch, none => .node f ch
  | .node _ ch, some ⟨i, p⟩ => TermPos.subterm (ch i) p

private theorem TermPos.subterm_root {B : RankedAlphabet.{v}} {α : Type w}
    (u : RTreeTerm B α) : TermPos.subterm u (TermPos.root u) = u := by
  cases u <;> rfl

private theorem TermPos.isLinear_subterm {B : RankedAlphabet.{v}} {α : Type w}
    {u : RTreeTerm B α} (hu : u.IsLinear) (p : TermPos u) :
    (TermPos.subterm u p).IsLinear := by
  induction u with
  | var _ => exact hu
  | node f ch ih =>
    cases p with
    | none => exact hu
    | some ip =>
      cases hu with
      | node _ _ hch _ => exact ih ip.fst (hch ip.fst) ip.snd

private abbrev ImageState {A : RankedAlphabet.{u}} {B : RankedAlphabet.{v}}
    (M : TreeAutomaton A) (h : TreeHom A B) {n : ℕ} (eA : A.Symbol ≃ Fin n) : Type :=
  M.State ⊕ ((k : Fin n) × (Fin (A.rank (eA.symm k)) → M.State) × TermPos (h.map (eA.symm k)))

private noncomputable abbrev imageEpsNFTA {A : RankedAlphabet.{u}} {B : RankedAlphabet.{v}}
    (M : TreeAutomaton A) (h : TreeHom A B) {n : ℕ} (eA : A.Symbol ≃ Fin n) : EpsNFTA B :=
  open scoped Classical in
  { State := ImageState M h eA
    delta := fun g rqs =>
      Finset.univ.filter fun st =>
        match st with
        | Sum.inl _ => False
        | Sum.inr ⟨k, qs, p⟩ =>
            (∀ i, qs i ∈ M.reachableStates) ∧
            ∃ ch' : Fin (B.rank g) → RTreeTerm B (Fin (A.rank (eA.symm k))),
              TermPos.subterm (h.map (eA.symm k)) p = .node g ch' ∧
              ∀ j, ∃ p', TermPos.subterm (h.map (eA.symm k)) p' = ch' j ∧
                rqs j = Sum.inr ⟨k, qs, p'⟩
    eps := fun st =>
      Finset.univ.filter fun st' =>
        match st, st' with
        | Sum.inl q, Sum.inr ⟨k, qs, p⟩ =>
            (∀ i, qs i ∈ M.reachableStates) ∧
            ∃ i, TermPos.subterm (h.map (eA.symm k)) p = .var i ∧ qs i = q
        | Sum.inr ⟨k, qs, p⟩, Sum.inl q =>
            (∀ i, qs i ∈ M.reachableStates) ∧
            p = TermPos.root (h.map (eA.symm k)) ∧ q = M.delta (eA.symm k) qs
        | _, _ => False
    accept := M.accept.image Sum.inl }

private theorem imageEpsNFTA_complete {A : RankedAlphabet.{u}} {B : RankedAlphabet.{v}}
    (M : TreeAutomaton A) (h : TreeHom A B) {n : ℕ} (eA : A.Symbol ≃ Fin n) (t : RTree A) :
    (imageEpsNFTA M h eA).Reaches (h.apply t) (Sum.inl (M.eval t)) := by
  classical
  induction t with
  | node f children ih =>
    obtain ⟨k, rfl⟩ := eA.symm.surjective f
    let qs := fun i => M.eval (children i)
    have hreach : ∀ i, qs i ∈ M.reachableStates := fun i =>
      (M.mem_reachableStates_iff _).mpr ⟨children i, rfl⟩
    have hsub : ∀ (u : RTreeTerm B (Fin (A.rank (eA.symm k))))
        (emb : TermPos u → TermPos (h.map (eA.symm k))),
        (∀ p, TermPos.subterm (h.map (eA.symm k)) (emb p) = TermPos.subterm u p) →
        (imageEpsNFTA M h eA).Reaches (u.subst fun i => h.apply (children i))
          (Sum.inr ⟨k, qs, emb (TermPos.root u)⟩) := by
      intro u
      induction u with
      | var i =>
        intro emb hemb
        exact .eps _ _ _ (ih i)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach, i, hemb (), rfl⟩)
      | node g ch ihu =>
        intro emb hemb
        refine .node g _ (fun j => Sum.inr ⟨k, qs, emb (some ⟨j, TermPos.root (ch j)⟩)⟩) _
          (fun j => ihu j (fun p => emb (some ⟨j, p⟩)) (fun p => hemb (some ⟨j, p⟩))) ?_
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach, ch, hemb none, fun j =>
          ⟨emb (some ⟨j, TermPos.root (ch j)⟩),
            (hemb (some ⟨j, TermPos.root (ch j)⟩)).trans (TermPos.subterm_root _), rfl⟩⟩
    exact .eps _ _ _ (hsub _ id fun _ => rfl)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach, rfl, rfl⟩)

private def ImageInv {A : RankedAlphabet.{u}} {B : RankedAlphabet.{v}}
    (M : TreeAutomaton A) (h : TreeHom A B) {n : ℕ} (eA : A.Symbol ≃ Fin n)
    (s : RTree B) : ImageState M h eA → Prop
  | Sum.inl q => ∃ t : RTree A, M.eval t = q ∧ h.apply t = s
  | Sum.inr ⟨k, qs, p⟩ =>
      ∃ ts : Fin (A.rank (eA.symm k)) → RTree A,
        (∀ i, M.eval (ts i) = qs i) ∧
        (TermPos.subterm (h.map (eA.symm k)) p).subst (fun i => h.apply (ts i)) = s

private theorem imageEpsNFTA_sound {A : RankedAlphabet.{u}} {B : RankedAlphabet.{v}}
    (M : TreeAutomaton A) (h : TreeHom A B) (hlin : h.IsLinear) {n : ℕ} (eA : A.Symbol ≃ Fin n)
    {s : RTree B} {st : (imageEpsNFTA M h eA).State} (hr : (imageEpsNFTA M h eA).Reaches s st) :
    ImageInv M h eA s st := by
  classical
  have hdef : ∀ {f : A.Symbol} {qs : Fin (A.rank f) → M.State},
      (∀ i, qs i ∈ M.reachableStates) → ∃ ts : Fin (A.rank f) → RTree A,
        ∀ i, M.eval (ts i) = qs i :=
    fun hreach => Classical.axiomOfChoice fun i => (M.mem_reachableStates_iff _).mp (hreach i)
  induction hr with
  | node g children rqs st _ hstep ih =>
    rcases st with q | ⟨k, qs, p⟩
    · exact (Finset.mem_filter.mp hstep).2.elim
    · rcases (Finset.mem_filter.mp hstep).2 with ⟨hreach, ch', hsub, hch⟩
      obtain ⟨defT, hdefT⟩ := hdef hreach
      have hch_ih : ∀ j, ∃ ts : Fin (A.rank (eA.symm k)) → RTree A,
          (∀ i, M.eval (ts i) = qs i) ∧ (ch' j).subst (fun i => h.apply (ts i)) = children j := by
        intro j
        rcases hch j with ⟨p', hp', hrqs⟩
        simpa only [hrqs, ImageInv, hp'] using ih j
      choose ts_j hts_eval hts_eq using hch_ih
      have hlin_node : (RTreeTerm.node g ch').IsLinear :=
        hsub ▸ TermPos.isLinear_subterm (hlin (eA.symm k)) p
      cases hlin_node with
      | node _ _ _ hdisj =>
        let ts i := if hex : ∃ j, (ch' j).OccursIn i then ts_j hex.choose i else defT i
        refine ⟨ts, fun i => ?_, ?_⟩
        · dsimp only [ts]
          split_ifs with hex
          · exact hts_eval hex.choose i
          · exact hdefT i
        · rw [hsub, RTreeTerm.subst_node]
          refine congrArg (RTree.node g) (funext fun j =>
            (RTreeTerm.subst_congr fun i hi => ?_).trans (hts_eq j))
          have hex : ∃ j', (ch' j').OccursIn i := ⟨j, hi⟩
          have huniq : hex.choose = j :=
            by_contra fun hne => hdisj _ j hne i ⟨hex.choose_spec, hi⟩
          simp only [ts, hex, ↓reduceDIte, huniq]
  | eps s st st' _ heps ih =>
    rcases st with q | ⟨k, qs, p⟩ <;> rcases st' with q' | ⟨k', qs', p'⟩
    · exact (Finset.mem_filter.mp heps).2.elim
    · rcases (Finset.mem_filter.mp heps).2 with ⟨hreach, i₀, hsub, rfl⟩
      rcases ih with ⟨t₀, ht₀, hs₀⟩
      obtain ⟨defT, hdefT⟩ := hdef hreach
      refine ⟨fun i => if i = i₀ then t₀ else defT i, fun i => ?_, ?_⟩
      · dsimp only
        split_ifs with hi
        · exact hi ▸ ht₀
        · exact hdefT i
      · simp [hsub, hs₀]
    · rcases (Finset.mem_filter.mp heps).2 with ⟨_, rfl, rfl⟩
      rcases ih with ⟨ts, hts_eval, hts_eq⟩
      rw [TermPos.subterm_root] at hts_eq
      exact ⟨.node (eA.symm k) ts, congrArg (M.delta (eA.symm k)) (funext hts_eval), hts_eq⟩
    · exact (Finset.mem_filter.mp heps).2.elim

/-- **Closure of regular tree languages under linear tree homomorphisms**
[ComonEtAl2008, Theorem 1.4.3; GecsegSteinby1997]: if `h : TreeHom A B` is linear (possibly
erasing or variable-only) and `L` is a regular tree language over `A`, then `h.apply '' L` is
regular over `B`. -/
theorem IsRegular.image_treeHom_of_isLinear {A : RankedAlphabet.{u}} {B : RankedAlphabet.{v}}
    (h : TreeHom A B) (hlin : h.IsLinear) {L : Set (RTree A)} (hL : IsRegular L) :
    IsRegular (h.apply '' L) := by
  classical
  rcases hL with ⟨M, rfl⟩
  let eA := Fintype.equivFin A.Symbol
  refine (isRegular_iff_exists_epsNFTA _).mpr ⟨imageEpsNFTA M h eA, Set.ext fun s => ?_⟩
  constructor
  · rintro ⟨st, hacc, hr⟩
    rw [Finset.mem_image] at hacc
    rcases hacc with ⟨q, hq, rfl⟩
    rcases imageEpsNFTA_sound M h hlin eA hr with ⟨t, rfl, rfl⟩
    exact ⟨t, hq, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨Sum.inl (M.eval t), Finset.mem_image_of_mem Sum.inl ht,
      imageEpsNFTA_complete M h eA t⟩

end LinearImage

/-! ### Non-Closure Under General (Non-Linear) Tree Homomorphisms -/

section NonLinearCounterexample

private abbrev dupSrcAlpha : RankedAlphabet.{0} where
  Symbol := Bool
  rank b := if b then 1 else 0

private abbrev dupDstAlpha : RankedAlphabet.{0} where
  Symbol := Bool
  rank b := if b then 2 else 0

private def dupChain : ℕ → RTree dupSrcAlpha
  | 0 => .node (A := dupSrcAlpha) false Fin.elim0
  | n + 1 => .node (A := dupSrcAlpha) true fun _ => dupChain n

/-- **Non-closure of regular tree languages under general (non-linear) tree homomorphisms**
[ComonEtAl2008, §1.4; GecsegSteinby1997]: there exist finite ranked alphabets `A, B`, a
(non-linear) tree homomorphism `h : TreeHom A B`, and a regular tree language `L` over `A` whose
image `h.apply '' L` is not regular. -/
theorem exists_treeHom_isRegular_not_isRegular_image :
    ∃ (A B : RankedAlphabet.{0}) (h : TreeHom A B) (L : Set (RTree A)),
      IsRegular L ∧ ¬ IsRegular (h.apply '' L) := by
  let h : TreeHom dupSrcAlpha dupDstAlpha :=
    { map
        | false => RTreeTerm.ofRTree (.node (A := dupDstAlpha) false Fin.elim0)
        | true => .node (A := dupDstAlpha) true fun _ => .var ⟨0, by decide⟩ }
  refine ⟨dupSrcAlpha, dupDstAlpha, h, Set.univ, IsRegular.univ, fun ⟨M, hM⟩ => ?_⟩
  obtain ⟨m, n, hne, heval⟩ :=
    Finite.exists_ne_map_eq_of_infinite fun k => M.eval (h.apply (dupChain k))
  have hstep : ∀ k, h.apply (dupChain (k + 1)) =
      .node (A := dupDstAlpha) true fun _ => h.apply (dupChain k) := fun _ => rfl
  let t : RTree dupDstAlpha := .node (A := dupDstAlpha) true fun i =>
    if i.val = 0 then h.apply (dupChain m) else h.apply (dupChain n)
  have hmem : t ∈ h.apply '' Set.univ := by
    rw [← hM, TreeAutomaton.mem_language_iff]
    have hteq : M.eval t = M.eval (h.apply (dupChain (n + 1))) := by
      rw [hstep n]
      refine congrArg (M.delta true) (funext fun i => ?_)
      fin_cases i
      · exact heval
      · rfl
    rw [hteq, ← TreeAutomaton.mem_language_iff, hM]
    exact ⟨dupChain (n + 1), Set.mem_univ _, rfl⟩
  rcases hmem with ⟨⟨s, ch⟩, _, hs⟩
  cases s with
  | false => simp [h, RTreeTerm.subst_ofRTree, t] at hs
  | true =>
    simp only [TreeHom.apply_node, h, RTreeTerm.subst_node, RTreeTerm.subst_var, t,
      RTree.node.injEq, heq_eq_eq, true_and] at hs
    have heq : h.apply (dupChain m) = h.apply (dupChain n) :=
      (congrFun hs ⟨0, by decide⟩).symm.trans (congrFun hs ⟨1, by decide⟩)
    have hsz : StrictMono fun k => (h.apply (dupChain k)).size :=
      strictMono_nat_of_lt_succ fun k => by
        rw [hstep k, RTree.size_node, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp only [dupDstAlpha, ↓reduceIte, smul_eq_mul]
        omega
    exact hne (hsz.injective (congrArg RTree.size heq))

/-- Boundary witness exercising decidable emptiness on both a nonempty automaton and an empty
automaton. -/
private example :
    ({ State := Fin 2, delta := fun _ _ => 0, accept := {0} } :
        TreeAutomaton dupSrcAlpha).language.Nonempty ∧
    ¬ ({ State := Fin 2, delta := fun _ _ => 0, accept := {1} } :
        TreeAutomaton dupSrcAlpha).language.Nonempty := by
  refine ⟨⟨dupChain 0, ?_⟩, ?_⟩
  · change (0 : Fin 2) ∈ ({0} : Finset (Fin 2))
    exact Finset.mem_singleton_self 0
  · rw [TreeAutomaton.nonempty_language_iff]
    decide

end NonLinearCounterexample

end Cslib.Automata.Tree
