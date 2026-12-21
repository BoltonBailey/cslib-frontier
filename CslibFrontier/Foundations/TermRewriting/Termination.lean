/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.TermRewriting.CriticalPair
public import Mathlib.ModelTheory.Semantics
import Cslib.Foundations.Relation.Termination

/-!
# Termination of Term Rewriting Systems via Monotone Algebras

This module formalizes the semantic termination method for first-order term rewriting systems via
monotone `L`-algebras [Jantzen1997, Baader1998]. Reusing Mathlib's `FirstOrder.Language.Structure`
and `FirstOrder.Language.Term.realize`, an interpretation in a nonempty carrier `A` equipped with
a well-founded relation `lt` in which every function symbol is strictly monotone in every argument
certifies termination (`Relation.Terminating`) whenever every rewrite rule strictly decreases under
all variable assignments. Conversely, every terminating TRS is compatible with a monotone
`L`-algebra (the term algebra ordered by the inverse transitive closure of `Step R`).

## Main definitions

* `Cslib.TermRewriting.StrictlyMonotone`: strict monotonicity of all function interpretations of an
  `L`-structure in every coordinate with respect to a relation `lt`.

## Main results

* `Cslib.TermRewriting.realize_fill_lt`: single-hole term contexts preserve strict decrease under
  any strictly monotone `L`-structure.
* `Cslib.TermRewriting.realize_lt_of_step`: every single rewrite step strictly decreases term
  realization when all rules decrease under all assignments.
* `Cslib.TermRewriting.terminating_of_strictlyMonotone`: monotone-algebra termination criterion for
  `Step R` on `L.Term β` for every variable type `β`.
* `Cslib.TermRewriting.terminating_iff_exists_monotone_algebra`: exact soundness and completeness
  characterization of `Terminating (Step (β := α) R)` via well-founded strictly ordered monotone
  `L`-algebras.

## References

* [F. Baader, T. Nipkow, *Term Rewriting and All That*][Baader1998]
* [M. Jantzen, *Basics of Term Rewriting*][Jantzen1997]
-/

public section

namespace Cslib.TermRewriting

open FirstOrder FirstOrder.Language Relation

universe u v w w' w''

variable {L : FirstOrder.Language.{u, v}} {α : Type w} {β : Type w'} {A : Type w''}

/-! ### Monotone `L`-Algebras and Termination -/

/-- An `L`-structure on `A` is strictly monotone with respect to `lt` when every `n`-ary function
symbol preserves `lt` in each argument position. -/
@[expose] def StrictlyMonotone [L.Structure A] (lt : A → A → Prop) : Prop :=
  ∀ {n : ℕ} (f : L.Functions n) (args : Fin n → A) (i : Fin n) {x y : A},
    lt x y →
      lt (Structure.funMap f (Function.update args i x))
        (Structure.funMap f (Function.update args i y))

/-- Filling a single-hole context preserves strict decrease in a strictly monotone `L`-structure. -/
theorem realize_fill_lt [L.Structure A] {lt : A → A → Prop}
    (hmono : StrictlyMonotone (L := L) lt) (c : Context L β) (v : β → A)
    {u t : L.Term β} (h : lt (u.realize v) (t.realize v)) :
    lt ((c.fill u).realize v) ((c.fill t).realize v) := by
  induction c with
  | hole => exact h
  | func f i ctx args ih =>
    have hup (w : L.Term β) : (fun j => (Function.update args i w j).realize v) =
        Function.update (fun j => (args j).realize v) i (w.realize v) :=
      funext (Function.apply_update (fun _ => Term.realize v) args i w)
    simpa only [Context.fill_func, Term.realize_func, hup] using
      hmono f (fun j => (args j).realize v) i ih

/-- Under a strictly monotone `L`-structure in which every rule strictly decreases for all
assignments, every single rewrite step strictly decreases term realization. -/
theorem realize_lt_of_step [L.Structure A] {lt : A → A → Prop}
    (hmono : StrictlyMonotone (L := L) lt) {R : Set (Rule L α)}
    (hrules : ∀ r ∈ R, ∀ ρ : α → A, lt (r.rhs.realize ρ) (r.lhs.realize ρ))
    (v : β → A) {s t : L.Term β} (h : Step R s t) :
    lt (t.realize v) (s.realize v) := by
  obtain ⟨r, hr, c, σ, rfl, rfl⟩ := step_iff_exists_context.mp h
  refine realize_fill_lt hmono c v ?_
  simpa only [Term.realize_subst] using hrules r hr (fun x => (σ x).realize v)

/-- **Monotone-algebra termination criterion:** a term rewriting system `R` is terminating on
`L.Term β` (for every variable type `β`) whenever there is a nonempty strictly monotone
`L`-structure on a carrier `A` with a well-founded relation `lt` in which every rule strictly
decreases under all variable assignments. -/
theorem terminating_of_strictlyMonotone [L.Structure A] [Nonempty A] {lt : A → A → Prop}
    (hwf : WellFounded lt) (hmono : StrictlyMonotone (L := L) lt) {R : Set (Rule L α)}
    (hrules : ∀ r ∈ R, ∀ ρ : α → A, lt (r.rhs.realize ρ) (r.lhs.realize ρ)) :
    Terminating (Step (β := β) R) := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  exact Subrelation.wf (fun h => realize_lt_of_step hmono hrules (fun _ => a₀) h)
    (InvImage.wf (Term.realize fun _ => a₀) hwf)

@[instance_reducible]
private def termStructure (L : FirstOrder.Language.{u, v}) (α : Type w) :
    L.Structure (L.Term α) where
  funMap f ts := Term.func f ts
  RelMap _ _ := False

private theorem realize_termStructure (σ : α → L.Term β) (t : L.Term α) :
    @Term.realize L (L.Term β) (termStructure L β) α σ t = t.subst σ := by
  induction t with
  | var _ => rfl
  | func _ _ ih =>
    simp only [Term.realize_func, Term.subst]
    congr 1
    funext i
    exact ih i

/-- **Monotone-algebra characterization of termination:** a term rewriting system `R` is
terminating on `L.Term α` if and only if there exists a nonempty `L`-structure `A` with a
well-founded strict order `lt` in which every function symbol is strictly monotone and every rule
strictly decreases under every variable assignment [Jantzen1997, Baader1998]. -/
theorem terminating_iff_exists_monotone_algebra {R : Set (Rule L α)} :
    Terminating (Step (β := α) R) ↔
      ∃ (A : Type max u w) (_ : Nonempty A) (_ : L.Structure A) (lt : A → A → Prop),
        WellFounded lt ∧ IsStrictOrder A lt ∧ StrictlyMonotone (L := L) lt ∧
        ∀ r ∈ R, ∀ ρ : α → A, lt (r.rhs.realize ρ) (r.lhs.realize ρ) := by
  constructor
  · intro hterm
    by_cases hne : Nonempty (L.Term α)
    · let : L.Structure (L.Term α) := termStructure L α
      let lt : L.Term α → L.Term α → Prop := fun t s => TransGen (Step R) s t
      have : Std.Irrefl lt := ⟨hterm.to_acyclic.irrefl⟩
      have : IsTrans (L.Term α) lt := ⟨fun _ _ _ h1 h2 => h2.trans h1⟩
      refine ⟨L.Term α, hne, inferInstance, lt, hterm.to_transGen, ⟨⟩, ?_, ?_⟩
      · intro n f args i x y hxy
        exact TransGen.lift (Context.func f i .hole args).fill
          (fun _ _ h => h.context (.func f i .hole args)) _ _ hxy
      · intro r hr ρ
        simpa only [lt, realize_termStructure] using TransGen.single (step_root hr ρ)
    · let : L.Structure PUnit.{max u w + 1} := ⟨fun _ _ => PUnit.unit, fun _ _ => False⟩
      let lt : PUnit.{max u w + 1} → PUnit.{max u w + 1} → Prop := fun _ _ => False
      have : Std.Irrefl lt := ⟨fun _ h => h⟩
      have : IsTrans PUnit.{max u w + 1} lt := ⟨fun _ _ _ h _ => h⟩
      refine ⟨PUnit.{max u w + 1}, ⟨PUnit.unit⟩, inferInstance, lt,
        ⟨fun x => Acc.intro x fun _ h => h.elim⟩, ⟨⟩, fun _ _ _ _ _ h => h, ?_⟩
      intro r _ _
      exact (hne ⟨r.lhs⟩).elim
  · rintro ⟨A, hne, hstr, lt, hwf, _, hmono, hrules⟩
    exact terminating_of_strictlyMonotone hwf hmono hrules

/-! ### Checked Free-Monoid Convergent TRS Demonstration and Boundary Witnesses -/

section Examples

private abbrev monoidLang : FirstOrder.Language.{0, 0} where
  Functions
    | 0 => Unit
    | 2 => Unit
    | _ => Empty
  Relations _ := Empty

private noncomputable def monoidLangDecEq : ∀ n, DecidableEq (monoidLang.Functions n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | 2 => inferInstanceAs (DecidableEq Unit)
  | 1 | _ + 3 => inferInstanceAs (DecidableEq Empty)

private abbrev oneTerm : monoidLang.Term β :=
  Constants.term (L := monoidLang) ()

private abbrev mulTerm (s t : monoidLang.Term β) : monoidLang.Term β :=
  Functions.apply₂ (L := monoidLang) () s t

private def rAssoc : Rule monoidLang ℕ :=
  ⟨mulTerm (mulTerm (.var 0) (.var 1)) (.var 2),
   mulTerm (.var 0) (mulTerm (.var 1) (.var 2))⟩

private def rLeftId : Rule monoidLang ℕ :=
  ⟨mulTerm oneTerm (.var 0), .var 0⟩

private def rRightId : Rule monoidLang ℕ :=
  ⟨mulTerm (.var 0) oneTerm, .var 0⟩

private def monoidRules : List (Rule monoidLang ℕ) :=
  [rAssoc, rLeftId, rRightId]

@[instance_reducible]
private noncomputable def monoidStructure : monoidLang.Structure ℕ where
  funMap := fun {n} f a =>
    match n, f with
    | 0, () => 1
    | 2, () => 2 * a 0 + a 1 + 1
  RelMap := fun {_} r => Empty.elim r

private theorem monoid_terminating :
    Terminating (Step (β := β) {r | r ∈ monoidRules}) := by
  refine @terminating_of_strictlyMonotone _ _ _ _ monoidStructure inferInstance (· < ·)
    Nat.lt_wfRel.wf ?_ _ ?_
  · intro n f a i x y hxy
    match n, f with
    | 2, () =>
      have hi : i = 0 ∨ i = 1 := match i with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
      change 2 * Function.update a i x 0 + Function.update a i x 1 + 1 <
        2 * Function.update a i y 0 + Function.update a i y 1 + 1
      rcases hi with rfl | rfl <;>
        simp only [Function.update_self, Function.update_of_ne, ne_eq,
          Fin.one_eq_zero_iff, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, not_false_eq_true] <;>
        omega
  · intro r hr ρ
    simp only [monoidRules, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      simp only [rAssoc, rLeftId, rRightId, Constants.term, Functions.apply₂, Term.realize_func,
        Term.realize_var, Structure.funMap, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] <;>
      omega

private theorem step_assoc (a b c : monoidLang.Term β) :
    Step {r | r ∈ monoidRules} (mulTerm (mulTerm a b) c) (mulTerm a (mulTerm b c)) := by
  let σ : ℕ → monoidLang.Term β
    | 0 => a
    | 1 => b
    | _ => c
  simpa only [rAssoc, subst_apply₂, Term.subst, σ] using
    step_root (R := {r | r ∈ monoidRules}) (List.mem_cons_self ..) σ

private theorem step_leftId (a : monoidLang.Term β) :
    Step {r | r ∈ monoidRules} (mulTerm oneTerm a) a := by
  simpa only [rLeftId, subst_apply₂, subst_constants_term, Term.subst] using
    step_root (R := {r | r ∈ monoidRules})
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (fun _ => a)

private theorem step_rightId (a : monoidLang.Term β) :
    Step {r | r ∈ monoidRules} (mulTerm a oneTerm) a := by
  simpa only [rRightId, subst_apply₂, subst_constants_term, Term.subst] using
    step_root (R := {r | r ∈ monoidRules})
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (fun _ => a)

private theorem monoid_criticalPairs_joinable :
    ∀ t₁ t₂, IsCriticalPair {r | r ∈ monoidRules} t₁ t₂ →
      Join (ReflTransGen (Step {r | r ∈ monoidRules})) t₁ t₂ := by
  let _ := monoidLangDecEq
  refine criticalPairs_joinable_of_criticalPairsOfList (R := monoidRules) fun p hp => ?_
  have hne_al : rAssoc ≠ rLeftId := by decide
  have hne_ar : rAssoc ≠ rRightId := by decide
  have hne_lr : rLeftId ≠ rRightId := by decide
  simp only [criticalPairsOfList, monoidRules,
    List.flatMap_cons, List.flatMap_nil, List.filterMap_cons, List.filterMap_nil,
    hne_al, hne_al.symm, hne_ar, hne_ar.symm, hne_lr, hne_lr.symm,
    true_and, false_and, ↓reduceIte] at hp
  simp only [rAssoc, rLeftId, rRightId,
    relabel_apply₂, relabel_constants_term, Term.relabel,
    nonVarPositions_apply₂, nonVarPositions_constants_term, nonVarPositions_var,
    List.flatMap_cons, List.flatMap_nil, List.cons_ne_nil,
    atPos?_nil, atPos?_apply₂_zero, atPos?_apply₂_one,
    replaceAt?_nil, replaceAt?_apply₂_zero,
    unify, unifyList_apply₂_apply₂_same, unifyList_var_apply₂, unifyList_apply₂_var,
    unifyList_var_constants_term, unifyList_constants_term_var,
    unifyList_apply₂_constants_term, unifyList_constants_term_apply₂,
    unifyList_var_var, unifyList_nil,
    Term.varFinset, Finset.mem_union, Finset.mem_singleton, reduceCtorEq, or_self,
    ↓reduceIte, List.map_cons, List.map_nil, Term.subst, subst_constants_term, subst_apply₂,
    singleSubst, Function.update_of_ne, ne_eq,
    Sum.inl.injEq, Nat.one_ne_zero,
    not_false_eq_true, Option.map_some, List.append_nil, List.nil_append,
    List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [subst_apply₂, subst_constants_term, Term.subst, substComp_apply,
      Function.update_self, Function.update_of_ne, ne_eq, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.one_ne_zero,
      not_false_eq_true]
  · exact ⟨_, .single ((step_rightId _).apply₂_right () _), .refl⟩
  · exact ⟨_, .single (step_assoc _ _ _),
      .head (step_assoc _ _ _) (.single ((step_assoc _ _ _).apply₂_right () _))⟩
  · exact ⟨_, .single (step_leftId _), .refl⟩
  · exact ⟨_, .single ((step_leftId _).apply₂_right () _), .refl⟩
  · exact ⟨_, .refl, .refl⟩
  · exact ⟨_, .refl, .single ((step_rightId _).apply₂_right () _)⟩
  · exact ⟨_, .refl, .refl⟩

/-- Positive full-pipeline demonstration: the 3-rule free-monoid TRS
`{(x · y) · z → x · (y · z), e · x → x, x · e → x}` is terminating (via
`terminating_of_strictlyMonotone`), confluent (via `criticalPairsOfList` and Newman's lemma),
convergent, and hence assigns a unique normal form to every term in `monoidLang.Term β`. -/
private example :
    Convergent (Step (β := β) {r | r ∈ monoidRules}) ∧
      ∀ t : monoidLang.Term β,
        ∃! n, ReflTransGen (Step {r | r ∈ monoidRules}) t n ∧
          Normal (Step {r | r ∈ monoidRules}) n := by
  have hconv : Convergent (Step (β := β) {r | r ∈ monoidRules}) :=
    ⟨confluent_of_terminating_of_criticalPairs_joinable monoid_terminating
      monoid_criticalPairs_joinable, monoid_terminating⟩
  exact ⟨hconv, hconv.unique_normal⟩

/-- Boundary witness: `[Nonempty A]` is essential in `terminating_of_strictlyMonotone`. Over the
empty carrier `Empty`, all monotone-algebra premises hold vacuously for `{x → x}`, yet `Step`
admits an infinite cycle. -/
private example :
    letI : FirstOrder.Language.empty.Structure Empty :=
      ⟨fun {_} f => Empty.elim f, fun {_} r => Empty.elim r⟩
    let R : Set (Rule FirstOrder.Language.empty Unit) := {⟨.var (), .var ()⟩}
    WellFounded (fun _ _ : Empty => False) ∧
    StrictlyMonotone (L := FirstOrder.Language.empty) (A := Empty) (fun _ _ => False) ∧
    (∀ r ∈ R, ∀ _ : Unit → Empty, False) ∧
    ¬ Terminating (Step (β := Unit) R) := by
  intro R
  refine ⟨⟨fun x => Empty.elim x⟩, fun f => Empty.elim f, fun _ _ ρ => Empty.elim (ρ ()),
    fun hterm => ?_⟩
  have hstep : Step R (.var () : FirstOrder.Language.empty.Term Unit) (.var ()) :=
    step_root (Set.mem_singleton _) Term.var
  exact (Terminating.iff_isEmpty_chain.mp hterm).false ⟨fun _ => .var (), fun _ => hstep⟩

private abbrev nonMonoLang : FirstOrder.Language.{0, 0} where
  Functions
    | 0 => Bool
    | 1 => Unit
    | _ => Empty
  Relations _ := Empty

@[instance_reducible]
private noncomputable def nonMonoStructure : nonMonoLang.Structure ℕ where
  funMap := fun {n} f a =>
    match n, f with
    | 0, true => 1
    | 0, false => 0
    | 1, () => if a 0 = 0 then 2 else 0
  RelMap := fun {_} r => Empty.elim r

/-- Boundary witness: `StrictlyMonotone` is essential in `terminating_of_strictlyMonotone`. With
constants `c ↦ 1`, `d ↦ 0` and non-monotone unary `f(0) = 2`, `f(n + 1) = 0`, both rules `c → d`
and `f(d) → f(c)` strictly decrease under every assignment, yet `f(c) → f(d) → f(c)` loops. -/
private example :
    let c : nonMonoLang.Term Empty := Constants.term (L := nonMonoLang) true
    let d : nonMonoLang.Term Empty := Constants.term (L := nonMonoLang) false
    let f : nonMonoLang.Term Empty → nonMonoLang.Term Empty :=
      Functions.apply₁ (L := nonMonoLang) ()
    let R : Set (Rule nonMonoLang Empty) := {⟨c, d⟩, ⟨f d, f c⟩}
    (∀ r ∈ R, ∀ ρ : Empty → ℕ,
      @Term.realize _ _ nonMonoStructure _ ρ r.rhs <
        @Term.realize _ _ nonMonoStructure _ ρ r.lhs) ∧
    ¬ Terminating (Step (β := Empty) R) := by
  intro c d f R
  refine ⟨fun r hr ρ => ?_, fun hterm => ?_⟩
  · rcases hr with rfl | rfl <;>
      simp [c, d, f, Constants.term, Functions.apply₁, Structure.funMap]
  · have hcd : Step R c d := by
      simpa only [c, d, subst_constants_term] using
        step_root (R := R) (Set.mem_insert _ _) (Empty.elim : Empty → nonMonoLang.Term Empty)
    have h1 : Step R (f c) (f d) := hcd.apply₁ ()
    have h2 : Step R (f d) (f c) := by
      simpa only [c, d, f, subst_apply₁, subst_constants_term] using
        step_root (R := R) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
          (Empty.elim : Empty → nonMonoLang.Term Empty)
    refine (Terminating.iff_isEmpty_chain.mp hterm).false
      ⟨fun n => if n % 2 = 0 then f c else f d, fun n => ?_⟩
    by_cases hpar : n % 2 = 0
    · have hpar' : (n + 1) % 2 ≠ 0 := by omega
      simpa only [hpar, hpar', ↓reduceIte] using h1
    · have hpar' : (n + 1) % 2 = 0 := by omega
      simpa only [hpar, hpar', ↓reduceIte] using h2

end Examples

end Cslib.TermRewriting
