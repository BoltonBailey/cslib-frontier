/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.SecondOrder.Horn
public import CslibFrontier.Logics.Propositional.CNF.TwoCNF
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Pi

/-!
# Existential second-order Krom logic

An SO∃-Krom sentence `∃ R₁ … Rₖ, ⋀ᵢ ∀ x̄ᵢ, Cᵢ` existentially quantifies finitely many relation
variables over a conjunction of universally closed guarded 2-clauses. Each clause has the form
`guard → (lit₁? ∨ lit₂?)`, where `guard` is a formula of the base vocabulary and `lit₁?`, `lit₂?`
are at most two signed second-order literals (`R(ȳ)` or `¬R(ȳ)`). When both literal slots are
`none`, a satisfied guard yields `False` (an empty ground clause); when one slot is `none`, the
clause is a unit clause. Matching the clause shape of Grädel's textbook definition [Gradel2007,
§3.2.4, Definition 3.2.21], `guard` may be an arbitrary first-order formula of the base
vocabulary; `Sentence.IsQF` identifies the quantifier-free guard fragment (corresponding to the
quantifier-free formulation over successor structures attributed to [Gradel1992], whose full text
was not consulted).

Because every ground instance of every clause on a finite structure `M` has propositional width at
most two, satisfiability of `Φ` on `M` is characterized by its finite implication graph via the
theorem of Aspvall, Plass and Tarjan (`Cslib.Logic.PL.CNF.not_satisfiable_iff_of_width_le_two`):
`Φ` holds in `M` if and only if no empty clause has a satisfied guard and no ground atom has both
an implication path from its positive literal to its negative literal and a path back
(`Sentence.realize_iff_implicationGraph`).

`Sentence.toESO` embeds SO∃-Krom into ordinary existential second-order logic (`ESO.Sentence`) and
preserves truth (`Sentence.realize_toESO`), which also yields isomorphism invariance
(`Sentence.realize_iff_of_equiv`).

## Main definitions

* `Cslib.Logic.ESO.Krom.Lit`, `Cslib.Logic.ESO.Krom.Clause`, `Cslib.Logic.ESO.Krom.Sentence`:
  signed relation-variable literals, guarded Krom clauses (structurally restricted to at most two
  second-order literals), and SO∃-Krom sentences.
* `Cslib.Logic.ESO.Krom.Sentence.Realize`, `Cslib.Logic.ESO.Krom.Sentence.IsQF`,
  `Cslib.Logic.ESO.Krom.Sentence.IsUnary`: satisfaction, quantifier-free guards, and monadic/unary
  relation-variable arity restriction.
* `Cslib.Logic.ESO.Krom.Sentence.toESO`: embedding into existential second-order logic.
* `Cslib.Logic.ESO.Krom.Sentence.HasEmptyClause`, `Cslib.Logic.ESO.Krom.Sentence.Implies`:
  ground empty-clause witness and implication graph on a structure.

## Main results

* `Cslib.Logic.ESO.Krom.Sentence.realize_toESO`: SO∃-Krom is a fragment of SO∃.
* `Cslib.Logic.ESO.Krom.Sentence.realize_iff_of_equiv`: isomorphism invariance.
* `Cslib.Logic.ESO.Krom.Sentence.realize_iff_implicationGraph`: finite-model characterization of
  SO∃-Krom truth via the 2-SAT implication graph.

## References

* [E. Grädel, *Finite Model Theory and Descriptive Complexity*][Gradel2007], §3.2.4,
  Definition 3.2.21 for SO-KROM and its existential fragment Σ¹₁-KROM (with arbitrary first-order
  guards; Springer 2007 page numbers unverified).
* [E. Grädel, *Capturing complexity classes by fragments of second-order logic*][Gradel1992],
  the original source of the SO∃-Krom characterization of NL over successor structures (consulted
  through its abstract only; quantifier-free guard details and section/theorem locators are
  unverified).
* [B. Aspvall, M. F. Plass, R. E. Tarjan, *A linear-time algorithm for testing the truth of
  certain quantified boolean formulas*][AspvallPlassTarjan1979]
-/

public section

universe u v w w'

namespace Cslib.Logic.ESO.Krom

open FirstOrder Language Structure

/-! ### Signed second-order literals and guarded Krom clauses -/

/-- A signed second-order literal: a relation-variable atom paired with its polarity
(`true` for `R(ȳ)`, `false` for `¬R(ȳ)`). -/
structure Lit {V : Type} (arity : V → ℕ) (β : Type) where
  /-- The underlying relation-variable atom. -/
  atom : ESO.Horn.Atom arity β
  /-- Polarity of the literal (`true` = positive, `false` = negative). -/
  pol : Bool

variable {V : Type} {arity : V → ℕ} {M : Type w} {N : Type w'}

/-- A signed literal holds under relations `R` and variable assignment `v`. -/
@[expose]
def Lit.Holds {β : Type} (l : Lit arity β) (R : ∀ i, Set (Fin (arity i) → M))
    (v : β → M) : Prop :=
  if l.pol then l.atom.Holds R v else ¬ l.atom.Holds R v

/-- A guarded Krom clause `∀ x̄, guard x̄ → (lit₁? ∨ lit₂?)`. Its variables are `Fin width`. The
guard is a base-vocabulary formula, and at most two second-order literals appear in the head
disjunction; when both slots are `none`, a satisfied guard yields `False`. -/
structure Clause (L : Language.{u, v}) {V : Type} (arity : V → ℕ) where
  /-- The number of universally quantified variables. -/
  width : ℕ
  /-- The base-vocabulary guard. -/
  guard : L.Formula (Fin width)
  /-- First optional second-order literal. -/
  lit₁? : Option (Lit arity (Fin width))
  /-- Second optional second-order literal. -/
  lit₂? : Option (Lit arity (Fin width))

variable {L : Language.{u, v}}

/-- A Krom clause holds under relations `R` when every assignment satisfying its guard satisfies
at least one of its present second-order literals. -/
@[expose]
def Clause.Holds [L.Structure M] (C : Clause L arity) (R : ∀ i, Set (Fin (arity i) → M)) :
    Prop :=
  ∀ v : Fin C.width → M, C.guard.Realize v →
    C.lit₁?.elim False (fun l => l.Holds R v) ∨ C.lit₂?.elim False (fun l => l.Holds R v)

/-! ### Sentences -/

/-- An existential second-order Krom sentence: finitely many relation variables and a finite
conjunction of guarded Krom clauses over them. -/
structure Sentence (L : Language.{u, v}) where
  /-- The relation variables. -/
  Var : Type
  [finite : Finite Var]
  /-- The arity of each relation variable. -/
  arity : Var → ℕ
  /-- The guarded Krom clauses. -/
  clauses : List (Clause L arity)

attribute [instance] Sentence.finite

namespace Sentence

/-- An SO∃-Krom sentence holds in `M` when some relations satisfy all of its clauses. -/
@[expose]
def Realize (Φ : Sentence L) (M : Type w) [L.Structure M] : Prop :=
  ∃ R : ∀ i, Set (Fin (Φ.arity i) → M), ∀ C ∈ Φ.clauses, C.Holds R

/-- Every clause guard is quantifier-free. -/
@[expose]
def IsQF (Φ : Sentence L) : Prop :=
  ∀ C ∈ Φ.clauses, C.guard.IsQF

/-- Monadic/unary restriction: every existentially quantified relation variable has arity `1`. -/
@[expose]
def IsUnary (Φ : Sentence L) : Prop :=
  ∀ i : Φ.Var, Φ.arity i = 1

/-! ### Embedding into existential second-order logic -/

/-- A signed literal as a formula of `L` extended by the relation variables. -/
def _root_.Cslib.Logic.ESO.Krom.Lit.formula {β : Type} (l : Lit arity β) :
    (L.sum (varLanguage arity)).Formula β :=
  if l.pol then l.atom.formula else l.atom.formula.not

/-- A Krom clause as its universal closure `∀ x̄, guard → (lit₁? ∨ lit₂?)`. -/
noncomputable def _root_.Cslib.Logic.ESO.Krom.Clause.formula (C : Clause L arity) :
    (L.sum (varLanguage arity)).Sentence :=
  Formula.iAlls (Fin C.width) (Formula.relabel Sum.inr
    (((LHom.sumInl : L →ᴸ L.sum (varLanguage arity)).onFormula C.guard).imp
      (C.lit₁?.elim ⊥ Lit.formula ⊔ C.lit₂?.elim ⊥ Lit.formula)))

/-- The existential second-order sentence with the same relation variables, whose matrix is the
conjunction of the clause formulas. -/
noncomputable def toESO (Φ : Sentence L) : ESO.Sentence L where
  Var := Φ.Var
  arity := Φ.arity
  matrix := (Φ.clauses.map Clause.formula).foldr (· ⊓ ·) ⊤

end Sentence

section Embedding

variable [L.Structure M]

/-- The formula of a signed literal holds exactly when the literal does. -/
theorem Lit.realize_formula {β : Type} (l : Lit arity β) (R : ∀ i, Set (Fin (arity i) → M))
    (v : β → M) :
    letI := varLanguage.structure R
    (l.formula (L := L)).Realize v ↔ l.Holds R v := by
  let _ := varLanguage.structure R
  cases hp : l.pol
  · simp only [Lit.formula, Lit.Holds, hp, Bool.false_eq_true, ↓reduceIte, Formula.realize_not,
      ESO.Horn.Atom.realize_formula]
  · simp only [Lit.formula, Lit.Holds, hp, ↓reduceIte, ESO.Horn.Atom.realize_formula]

/-- The universal closure of a Krom clause holds exactly when the clause does. -/
theorem Clause.realize_formula (C : Clause L arity) (R : ∀ i, Set (Fin (arity i) → M)) :
    letI := varLanguage.structure R
    M ⊨ C.formula ↔ C.Holds R := by
  let _ := varLanguage.structure R
  have hopt (o : Option (Lit arity (Fin C.width))) (v : Fin C.width → M) :
      Formula.Realize (o.elim ⊥ Lit.formula : (L.sum (varLanguage arity)).Formula _) v ↔
        o.elim False (fun l => l.Holds R v) := by
    cases o with
    | none => exact Formula.realize_bot
    | some l => exact Lit.realize_formula l R v
  rw [Language.Sentence.Realize, Clause.formula, Formula.realize_iAlls]
  refine forall_congr' fun v => ?_
  rw [Formula.realize_relabel, Formula.realize_imp, Formula.realize_sup, LHom.realize_onFormula]
  exact imp_congr Iff.rfl (or_congr (hopt C.lit₁? v) (hopt C.lit₂? v))

/-- **SO∃-Krom is a fragment of SO∃.** The existential second-order sentence `Φ.toESO` holds
exactly when `Φ` does. -/
theorem Sentence.realize_toESO (Φ : Sentence L) : Φ.toESO.Realize M ↔ Φ.Realize M := by
  refine exists_congr fun (R : ∀ i, Set (Fin (Φ.arity i) → M)) => ?_
  let _ := varLanguage.structure R
  change M ⊨ ((Φ.clauses.map Clause.formula).foldr (· ⊓ ·) ⊤ :
    (L.sum (varLanguage Φ.arity)).Sentence) ↔ _
  rw [Language.Sentence.Realize, Formula.Realize, BoundedFormula.realize_foldr_inf,
    List.forall_mem_map]
  exact forall₂_congr fun C _ => Clause.realize_formula C R

/-- **Isomorphism invariance**: isomorphic structures satisfy the same SO∃-Krom sentences. -/
theorem Sentence.realize_iff_of_equiv [L.Structure N] (Φ : Sentence L) (e : M ≃[L] N) :
    Φ.Realize M ↔ Φ.Realize N := by
  rw [← Φ.realize_toESO, ← Φ.realize_toESO]
  exact Φ.toESO.realize_iff_of_equiv e

end Embedding

/-! ### Implication-graph semantics on finite structures -/

section ImplicationGraph

/-- A ground atom of `Φ` over domain `M`: a relation variable paired with an argument tuple. -/
abbrev GroundAtom (Φ : Sentence L) (M : Type w) :=
  Σ i : Φ.Var, Fin (Φ.arity i) → M

/-- A ground literal of `Φ` over domain `M`: a ground atom paired with its Boolean polarity. -/
abbrev GroundLit (Φ : Sentence L) (M : Type w) :=
  Std.Internal.Sat.Literal (GroundAtom Φ M)

/-- Ground a signed literal at an assignment `v : β → M`. -/
@[expose]
def Lit.ground {Φ : Sentence L} {β : Type} (l : Lit Φ.arity β) (v : β → M) :
    GroundLit Φ M :=
  (⟨l.atom.rel, v ∘ l.atom.args⟩, l.pol)

/-- Some 0-literal clause of `Φ` has its guard satisfied in `M`. -/
@[expose]
def Sentence.HasEmptyClause (Φ : Sentence L) (M : Type w) [L.Structure M] : Prop :=
  ∃ C ∈ Φ.clauses, C.lit₁? = none ∧ C.lit₂? = none ∧ ∃ v : Fin C.width → M, C.guard.Realize v

/-- **The ground implication graph** of `Φ` on `M`: an arc `ℓ → ℓ'` whenever some clause has a
satisfied guard whose ground literals witness `¬ℓ ∨ ℓ'`. -/
@[expose]
def Sentence.Implies (Φ : Sentence L) (M : Type w) [L.Structure M]
    (ℓ ℓ' : GroundLit Φ M) : Prop :=
  ∃ C ∈ Φ.clauses, ∃ v : Fin C.width → M, C.guard.Realize v ∧
    match C.lit₁?, C.lit₂? with
    | none, none => False
    | some l₁, none => ℓ = (l₁.ground v).negate ∧ ℓ' = l₁.ground v
    | none, some l₂ => ℓ = (l₂.ground v).negate ∧ ℓ' = l₂.ground v
    | some l₁, some l₂ =>
        (ℓ = (l₁.ground v).negate ∧ ℓ' = l₂.ground v) ∨
        (ℓ = (l₂.ground v).negate ∧ ℓ' = l₁.ground v)

private def groundClause {Φ : Sentence L} (C : Clause L Φ.arity) (v : Fin C.width → M) :
    PL.Clause (GroundAtom Φ M) :=
  match C.lit₁?, C.lit₂? with
  | none, none => []
  | some l₁, none => [l₁.ground v]
  | none, some l₂ => [l₂.ground v]
  | some l₁, some l₂ => [l₁.ground v, l₂.ground v]

private theorem length_groundClause_le_two {Φ : Sentence L} (C : Clause L Φ.arity)
    (v : Fin C.width → M) : (groundClause C v).length ≤ 2 := by
  unfold groundClause
  cases C.lit₁? <;> cases C.lit₂? <;> simp only [List.length_nil, List.length_cons] <;> omega

open scoped Classical in
/-- The finite grounded 2-CNF of `Φ` on a finite structure `M`. -/
private noncomputable def groundCNF (Φ : Sentence L) (M : Type w) [Finite M] [L.Structure M] :
    PL.CNF (GroundAtom Φ M) :=
  letI := Fintype.ofFinite M
  Φ.clauses.flatMap fun C =>
    ((Finset.univ : Finset (Fin C.width → M)).toList.filter fun v =>
      decide (C.guard.Realize v)).map (groundClause C)

private theorem mem_groundCNF_iff [Finite M] [L.Structure M] {Φ : Sentence L}
    {c : PL.Clause (GroundAtom Φ M)} :
    c ∈ groundCNF Φ M ↔
      ∃ C ∈ Φ.clauses, ∃ v : Fin C.width → M, C.guard.Realize v ∧ groundClause C v = c := by
  classical
  simp only [groundCNF, List.mem_flatMap, List.mem_map, List.mem_filter, Finset.mem_toList,
    Finset.mem_univ, true_and, decide_eq_true_eq]

private theorem eval_lit_ground {Φ : Sentence L} {β : Type} (l : Lit Φ.arity β)
    (σ : GroundAtom Φ M → Bool) (v : β → M) :
    (σ (l.ground v).1 = (l.ground v).2) ↔ l.Holds (fun i => {x | σ ⟨i, x⟩ = true}) v := by
  cases hp : l.pol <;>
    simp only [Lit.ground, Lit.Holds, ESO.Horn.Atom.Holds, hp, Set.mem_ofPred_eq,
      Bool.false_eq_true, ↓reduceIte, Bool.eq_false_iff, ne_eq]

private theorem eval_groundClause_iff {Φ : Sentence L} (C : Clause L Φ.arity)
    (σ : GroundAtom Φ M → Bool) (v : Fin C.width → M) :
    (groundClause C v).eval σ = true ↔
      C.lit₁?.elim False (fun l => l.Holds (fun i => {x | σ ⟨i, x⟩ = true}) v) ∨
      C.lit₂?.elim False (fun l => l.Holds (fun i => {x | σ ⟨i, x⟩ = true}) v) := by
  rw [PL.Clause.eval_eq_true_iff]
  unfold groundClause
  cases h₁ : C.lit₁? <;> cases h₂ : C.lit₂? <;>
    simp only [List.not_mem_nil, false_and, exists_false, Option.elim_none, Option.elim_some,
      or_self, exists_eq_left, eval_lit_ground, or_false, false_or,
      List.mem_cons, exists_eq_or_imp]

private theorem satisfiable_groundCNF_iff [Finite M] [L.Structure M] (Φ : Sentence L) :
    (groundCNF Φ M).Satisfiable ↔ Φ.Realize M := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨fun i => {x | σ ⟨i, x⟩ = true}, fun C hC v hg => ?_⟩
    exact (eval_groundClause_iff C σ v).mp
      ((PL.CNF.eval_eq_true_iff σ (groundCNF Φ M)).mp hσ _
        (mem_groundCNF_iff.mpr ⟨C, hC, v, hg, rfl⟩))
  · rintro ⟨R, hR⟩
    let σ : GroundAtom Φ M → Bool := fun a => decide (a.2 ∈ R a.1)
    have hRσ : (fun i => {x | σ ⟨i, x⟩ = true}) = R := by
      funext i
      ext x
      simp only [σ, Set.mem_ofPred_eq, decide_eq_true_eq]
    refine ⟨σ, (PL.CNF.eval_eq_true_iff σ (groundCNF Φ M)).mpr fun c hc => ?_⟩
    obtain ⟨C, hC, v, hg, rfl⟩ := mem_groundCNF_iff.mp hc
    rw [eval_groundClause_iff, hRσ]
    exact hR C hC v hg

private theorem nil_mem_groundCNF_iff [Finite M] [L.Structure M] (Φ : Sentence L) :
    [] ∈ groundCNF Φ M ↔ Φ.HasEmptyClause M := by
  rw [mem_groundCNF_iff, Sentence.HasEmptyClause]
  constructor
  · rintro ⟨C, hC, v, hg, heq⟩
    unfold groundClause at heq
    cases h₁ : C.lit₁? <;> cases h₂ : C.lit₂? <;> rw [h₁, h₂] at heq
    · exact ⟨C, hC, h₁, h₂, v, hg⟩
    · cases heq
    · cases heq
    · cases heq
  · rintro ⟨C, hC, h₁, h₂, v, hg⟩
    exact ⟨C, hC, v, hg, by simp only [groundClause, h₁, h₂]⟩

private theorem groundCNF_implies_iff [Finite M] [L.Structure M] (Φ : Sentence L)
    (ℓ ℓ' : GroundLit Φ M) :
    (groundCNF Φ M).Implies ℓ ℓ' ↔ Φ.Implies M ℓ ℓ' := by
  have hneg_eq {x y : GroundLit Φ M} (h : x.negate = y) : x = y.negate := by
    rw [← h, PL.negate_negate]
  simp only [PL.CNF.Implies, mem_groundCNF_iff, Sentence.Implies]
  constructor
  · rintro ⟨c, ⟨C, hC, v, hg, rfl⟩, hneg, hmem, hall⟩
    refine ⟨C, hC, v, hg, ?_⟩
    unfold groundClause at hneg hmem hall
    cases h₁ : C.lit₁? <;> cases h₂ : C.lit₂? <;> rw [h₁, h₂] at hneg hmem hall
    · cases hneg
    · simp only [List.mem_singleton] at hneg hmem
      exact ⟨hneg_eq hneg, hmem⟩
    · simp only [List.mem_singleton] at hneg hmem
      exact ⟨hneg_eq hneg, hmem⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hneg hmem hall
      have h1 := hall _ (Or.inl rfl)
      have h2 := hall _ (Or.inr rfl)
      rcases hneg with hn₁ | hn₂
      · rcases hmem with hm₁ | hm₂
        · rcases h2 with h21 | h22
          · exact Or.inl ⟨hneg_eq hn₁, hm₁.trans (hn₁.symm.trans h21.symm)⟩
          · exact Or.inl ⟨hneg_eq hn₁, h22.symm⟩
        · exact Or.inl ⟨hneg_eq hn₁, hm₂⟩
      · rcases hmem with hm₁ | hm₂
        · exact Or.inr ⟨hneg_eq hn₂, hm₁⟩
        · rcases h1 with h11 | h12
          · exact Or.inr ⟨hneg_eq hn₂, hm₂.trans (hn₂.symm.trans h11.symm)⟩
          · exact Or.inr ⟨hneg_eq hn₂, h12.symm⟩
  · rintro ⟨C, hC, v, hg, hcase⟩
    refine ⟨groundClause C v, ⟨C, hC, v, hg, rfl⟩, ?_⟩
    unfold groundClause
    cases h₁ : C.lit₁? <;> cases h₂ : C.lit₂? <;> rw [h₁, h₂] at hcase
    · exact False.elim hcase
    · rcases hcase with ⟨rfl, rfl⟩
      simp only [List.mem_singleton, PL.negate_negate, forall_eq, or_self, and_self]
    · rcases hcase with ⟨rfl, rfl⟩
      simp only [List.mem_singleton, PL.negate_negate, forall_eq, or_self, and_self]
    · rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨List.mem_cons.mpr (Or.inl (PL.negate_negate _)),
          List.mem_cons.mpr (Or.inr List.mem_cons_self), fun m hm => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact Or.inl (PL.negate_negate _).symm
        · exact Or.inr rfl
      · refine ⟨List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr (PL.negate_negate _))),
          List.mem_cons_self, fun m hm => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (PL.negate_negate _).symm

/-- **Implication-graph semantics of SO∃-Krom on finite structures.** By Aspvall, Plass and Tarjan
[AspvallPlassTarjan1979], an SO∃-Krom sentence holds in a finite structure `M` if and only if no
0-literal clause has a satisfied guard and no ground atom has implication paths in both directions
between its positive and negative literals. -/
theorem Sentence.realize_iff_implicationGraph [Finite M] [L.Structure M] (Φ : Sentence L) :
    Φ.Realize M ↔ ¬ Φ.HasEmptyClause M ∧
      ∀ a : GroundAtom Φ M,
        ¬ (Relation.ReflTransGen (Φ.Implies M) (a, true) (a, false) ∧
           Relation.ReflTransGen (Φ.Implies M) (a, false) (a, true)) := by
  have hw : ∀ c ∈ groundCNF Φ M, c.length ≤ 2 := by
    intro c hc
    obtain ⟨C, _, v, _, rfl⟩ := mem_groundCNF_iff.mp hc
    exact length_groundClause_le_two C v
  have himp : (groundCNF Φ M).Implies = Φ.Implies M :=
    funext₂ fun ℓ ℓ' => propext (groundCNF_implies_iff Φ ℓ ℓ')
  rw [← satisfiable_groundCNF_iff, ← not_iff_not,
    PL.CNF.not_satisfiable_iff_of_width_le_two hw, nil_mem_groundCNF_iff, himp]
  simp only [not_and, not_forall, not_not]
  tauto

end ImplicationGraph

end Cslib.Logic.ESO.Krom
