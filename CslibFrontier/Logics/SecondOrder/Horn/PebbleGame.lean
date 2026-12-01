/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.ModelTheory.Syntax
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Substructures
public import CslibFrontier.Logics.SecondOrder.Horn
import Mathlib.Data.Finset.Card

/-!
# Datalog Programs and the Existential Pebble Game

A *Datalog program* (positive-IDB Horn strict NP sentence) over a relational language `L` consists
of finitely many intensional (IDB) relation variables and finitely many Horn rules whose body
combines positive extensional (`L`-atomic) predicates with positive IDB atoms and whose head is
either an IDB atom or empty (a contradiction goal).

This module establishes two general semantic properties of Datalog programs:

1. **Finite-substructure transfer**: because bottom-up Datalog derivations are finite trees, a
   structure `B` satisfies a Datalog program whenever every finite nonempty substructure of `B`
   does.
2. **Existential `W`-pebble game preservation**: if every rule of a Datalog program has width at
   most `W`, `B` satisfies the program, and there exists an existential `W`-pebble winning family
   of partial homomorphisms from `M` to `B`, then `M` satisfies the program as well.

## Main definitions

* `Cslib.Logic.ESO.Horn.PebbleGame.DatalogAtom`, `DatalogRule`, `DatalogProgram`: syntax and
  Horn-SNP semantics of relational Datalog programs, together with the embedding
  `DatalogProgram.toHornSentence` into `Cslib.Logic.ESO.Horn.Sentence`.
* `Cslib.Logic.ESO.Horn.PebbleGame.PebbleFamily`: existential `W`-pebble winning family of partial
  homomorphisms.

## Main results

* `Cslib.Logic.ESO.Horn.PebbleGame.DatalogProgram.realize_toHornSentence`: agreement between
  Datalog Horn-SNP semantics and `Cslib.Logic.ESO.Horn.Sentence.Realize`.
* `Cslib.Logic.ESO.Horn.PebbleGame.datalog_realizeSNP_of_finite_substructures`: finite-substructure
  transfer for Datalog satisfaction.
* `Cslib.Logic.ESO.Horn.PebbleGame.datalog_realizeSNP_of_pebbleFamily`: existential `W`-pebble game
  preservation for width-`W` Datalog programs.

## References

* [E. Grädel, *Finite Model Theory and Descriptive Complexity*][Gradel2007], §3.2.3 (Definition
  3.2.12, p. 145), for the `Cslib.Logic.ESO.Horn.Sentence` target syntax.
* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004], for finite-model-theoretic Datalog
  and pebble games (self-contained formalization; specific section and theorem locators are
  unverified).
-/

public section

universe u v w

namespace Cslib.Logic.ESO.Horn.PebbleGame

open _root_.FirstOrder Language Structure Cslib.Logic

section DatalogSyntax

variable {L : Language.{u, v}}

/-- A positive extensional relational atom over `k` variables. -/
structure DatalogAtom (L : Language.{u, v}) (k : ℕ) where
  /-- Arity of the relational symbol. -/
  arity : ℕ
  /-- Relation symbol from `L`. -/
  rel : L.Relations arity
  /-- Argument variables. -/
  args : Fin arity → Fin k

/-- Realization of a positive relational atom. -/
def DatalogAtom.Holds {k : ℕ} (a : DatalogAtom L k)
    {M : Type w} [L.Structure M] (v : Fin k → M) : Prop :=
  RelMap a.rel (v ∘ a.args)

/-- A positive relational atom holds iff its relation holds on the substituted tuple. -/
@[simp]
theorem DatalogAtom.holds_iff {k : ℕ} (a : DatalogAtom L k)
    {M : Type w} [L.Structure M] (v : Fin k → M) :
    a.Holds v ↔ RelMap a.rel (v ∘ a.args) :=
  Iff.rfl

/-- Convert a `DatalogAtom` to a first-order `L`-formula. -/
def DatalogAtom.toFormula {k : ℕ} (a : DatalogAtom L k) : L.Formula (Fin k) :=
  BoundedFormula.rel a.rel fun i => Term.var (Sum.inl (a.args i))

/-- Realizing `a.toFormula` agrees with `a.Holds`. -/
@[simp]
theorem DatalogAtom.realize_toFormula {k : ℕ} (a : DatalogAtom L k)
    {M : Type w} [L.Structure M] (v : Fin k → M) :
    a.toFormula.Realize v ↔ a.Holds v := by
  simp [DatalogAtom.toFormula, DatalogAtom.Holds, Formula.Realize, BoundedFormula.Realize,
    Function.comp_def]

/-- A single Datalog rule with positive EDB and IDB body atoms and at most one IDB head atom. -/
structure DatalogRule (L : Language.{u, v}) {V : Type} (arity : V → ℕ) where
  /-- Number of universally quantified variables in the rule. -/
  width : ℕ
  /-- Positive `L`-atoms in the body. -/
  edbBody : List (DatalogAtom L width)
  /-- Positive IDB atoms in the body. -/
  idbBody : List (ESO.Horn.Atom arity (Fin width))
  /-- Optional IDB head atom (`none` represents an empty-head contradiction goal). -/
  head : Option (ESO.Horn.Atom arity (Fin width))

/-- A Datalog rule holds under an IDB interpretation `R` iff every variable assignment satisfying
all body atoms satisfies the head. -/
def DatalogRule.Holds {V : Type} {arity : V → ℕ}
    (C : DatalogRule L arity) {M : Type w} [L.Structure M]
    (R : ∀ i, Set (Fin (arity i) → M)) : Prop :=
  ∀ v : Fin C.width → M,
    (∀ a ∈ C.edbBody, a.Holds v) →
    (∀ b ∈ C.idbBody, b.Holds R v) →
    C.head.elim False fun h => h.Holds R v

/-- A Datalog rule holds under `R` iff every assignment satisfying its EDB and IDB body atoms
satisfies its head. -/
@[simp]
theorem DatalogRule.holds_iff {V : Type} {arity : V → ℕ}
    (C : DatalogRule L arity) {M : Type w} [L.Structure M]
    (R : ∀ i, Set (Fin (arity i) → M)) :
    C.Holds R ↔
      ∀ v : Fin C.width → M,
        (∀ a ∈ C.edbBody, a.Holds v) →
        (∀ b ∈ C.idbBody, b.Holds R v) →
        C.head.elim False fun h => h.Holds R v :=
  Iff.rfl

/-- A Datalog program (positive-IDB Horn SNP sentence) over `L`. -/
structure DatalogProgram (L : Language.{u, v}) where
  /-- The existentially quantified IDB predicates. -/
  Var : Type
  [finite : Finite Var]
  /-- Arity of each IDB predicate. -/
  arity : Var → ℕ
  /-- The Horn rules of the program. -/
  rules : List (DatalogRule L arity)

attribute [instance] DatalogProgram.finite

/-- Horn-SNP semantics of a Datalog program: there exist IDB relations satisfying every rule. -/
def DatalogProgram.RealizeSNP (prog : DatalogProgram L)
    (M : Type w) [L.Structure M] : Prop :=
  ∃ R : ∀ i, Set (Fin (prog.arity i) → M), ∀ C ∈ prog.rules, C.Holds R

/-- A Datalog program holds in `M` iff some interpretation of its IDB predicates satisfies every
rule. -/
@[simp]
theorem DatalogProgram.realizeSNP_iff (prog : DatalogProgram L)
    (M : Type w) [L.Structure M] :
    prog.RealizeSNP M ↔
      ∃ R : ∀ i, Set (Fin (prog.arity i) → M), ∀ C ∈ prog.rules, C.Holds R :=
  Iff.rfl

/-- Translation of a `DatalogProgram` to a `Cslib.Logic.ESO.Horn.Sentence`. -/
def DatalogProgram.toHornSentence (prog : DatalogProgram L) : ESO.Horn.Sentence L where
  Var := prog.Var
  arity := prog.arity
  clauses := prog.rules.map fun C =>
    { width := C.width
      guard := C.edbBody.foldr (fun a acc => a.toFormula ⊓ acc) ⊤
      body := C.idbBody
      head := C.head }

/-- Translating a `DatalogProgram` to an `ESO.Horn.Sentence` preserves satisfaction. -/
theorem DatalogProgram.realize_toHornSentence (prog : DatalogProgram L)
    (M : Type w) [L.Structure M] :
    prog.toHornSentence.Realize M ↔ prog.RealizeSNP M := by
  have hfold : ∀ {k : ℕ} (l : List (DatalogAtom L k)) (v : Fin k → M),
      (l.foldr (fun a acc => a.toFormula ⊓ acc) (⊤ : L.Formula (Fin k))).Realize v ↔
        ∀ a ∈ l, a.Holds v := by
    intro k l v
    induction l with
    | nil => simp [Formula.Realize]
    | cons a l ih =>
      simp only [List.foldr_cons, Formula.Realize, BoundedFormula.realize_inf]
      change a.toFormula.Realize v ∧
        (l.foldr (fun a acc => a.toFormula ⊓ acc) (⊤ : L.Formula (Fin k))).Realize v ↔ _
      rw [a.realize_toFormula, ih]
      simp
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨R, fun C hC v hed hid => ?_⟩
    let C' : ESO.Horn.Clause L prog.arity :=
      { width := C.width
        guard := C.edbBody.foldr (fun a acc => a.toFormula ⊓ acc) ⊤
        body := C.idbBody
        head := C.head }
    exact hR C' (List.mem_map.2 ⟨C, hC, rfl⟩) v ((hfold C.edbBody v).2 hed) hid
  · rintro ⟨R, hR⟩
    refine ⟨R, fun C' hC' v hg hid => ?_⟩
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hC'
    exact hR C hC v ((hfold C.edbBody v).1 hg) hid

/-- Maximum rule width over all rules of a Datalog program. -/
@[expose]
def DatalogProgram.maxWidth (prog : DatalogProgram L) : ℕ :=
  prog.rules.foldr (fun C acc => max C.width acc) 0

/-- Every rule of a Datalog program has width at most `prog.maxWidth`. -/
theorem DatalogProgram.width_le_maxWidth (prog : DatalogProgram L) {C} (hC : C ∈ prog.rules) :
    C.width ≤ prog.maxWidth := by
  have aux : ∀ rs : List (DatalogRule L prog.arity), C ∈ rs →
      C.width ≤ rs.foldr (fun r acc => max r.width acc) 0 := by
    intro rs
    induction rs with
    | nil => intro h; cases h
    | cons r rs ih =>
      intro h
      simp only [List.foldr_cons]
      rcases List.mem_cons.1 h with rfl | h
      · exact le_max_left _ _
      · exact (ih h).trans (le_max_right _ _)
  exact aux prog.rules hC

end DatalogSyntax

section PebblePreservation

variable {L : Language.{u, v}}

private def relSub [L.IsRelational] {M : Type w} [L.Structure M] (s : Set M) :
    L.Substructure M where
  carrier := s
  fun_mem f := isEmptyElim f

private def datalogStage (prog : DatalogProgram L) (M : Type w) [L.Structure M] :
    ℕ → ∀ i : prog.Var, Set (Fin (prog.arity i) → M)
  | 0, _ => ∅
  | t + 1, i =>
      datalogStage prog M t i ∪
        {x | ∃ C ∈ prog.rules, ∃ a : ESO.Horn.Atom prog.arity (Fin C.width),
          C.head = some a ∧
          ∃ (hvar : a.rel = i) (v : Fin C.width → M),
            (∀ e ∈ C.edbBody, e.Holds v) ∧
            (∀ b ∈ C.idbBody, b.Holds (datalogStage prog M t) v) ∧
            x = (v ∘ a.args) ∘ Fin.cast (by rw [hvar])}

private theorem datalogStage_mono (prog : DatalogProgram L) (M : Type w) [L.Structure M]
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (i : prog.Var) :
    datalogStage prog M t₁ i ⊆ datalogStage prog M t₂ i := by
  induction hle with
  | refl => exact Set.Subset.rfl
  | @step _ _ ih => exact ih.trans Set.subset_union_left

private theorem datalogStage_sub_of_holds (prog : DatalogProgram L) (M : Type w) [L.Structure M]
    (R : ∀ i : prog.Var, Set (Fin (prog.arity i) → M))
    (hR : ∀ C ∈ prog.rules, C.Holds R) :
    ∀ (t : ℕ) (i : prog.Var), datalogStage prog M t i ⊆ R i
  | 0, _ => Set.empty_subset _
  | t + 1, i => by
    rintro x (hx | ⟨C, hC, a, hhead, rfl, v, hed, hid, rfl⟩)
    · exact datalogStage_sub_of_holds prog M R hR t i hx
    · have hhold := (DatalogRule.holds_iff C R).1 (hR C hC) v hed fun b hb =>
        datalogStage_sub_of_holds prog M R hR t b.rel (hid b hb)
      rw [hhead] at hhold
      simpa [ESO.Horn.Atom.Holds] using hhold

/-- If every finite nonempty substructure of `B` satisfies `prog.RealizeSNP`, then `B` itself
satisfies `prog.RealizeSNP`. -/
theorem datalog_realizeSNP_of_finite_substructures [L.IsRelational]
    (prog : DatalogProgram L) (B : Type w) [L.Structure B] [Nonempty B]
    (hFin : ∀ (S : L.Substructure B) [Finite S] [Nonempty S], prog.RealizeSNP S) :
    prog.RealizeSNP B := by
  let R : ∀ i : prog.Var, Set (Fin (prog.arity i) → B) :=
    fun i => ⋃ t : ℕ, datalogStage prog B t i
  refine (DatalogProgram.realizeSNP_iff prog B).2
    ⟨R, fun C hC => (DatalogRule.holds_iff C R).2 fun v hed hid => ?_⟩
  have hstage : ∀ bs : List (ESO.Horn.Atom prog.arity (Fin C.width)),
      (∀ b ∈ bs, b.Holds R v) → ∃ T : ℕ, ∀ b ∈ bs, b.Holds (datalogStage prog B T) v := by
    intro bs
    induction bs with
    | nil => intro _; exact ⟨0, fun _ h => (List.not_mem_nil h).elim⟩
    | cons b bs ih =>
      intro hall
      obtain ⟨T₁, hT₁⟩ := Set.mem_iUnion.1 (hall b (List.mem_cons_self ..))
      obtain ⟨T₂, hT₂⟩ := ih fun b' hb' => hall b' (List.mem_cons_of_mem _ hb')
      refine ⟨max T₁ T₂, fun b' hb' => ?_⟩
      rcases List.mem_cons.1 hb' with rfl | hb'
      · exact datalogStage_mono prog B (le_max_left T₁ T₂) b'.rel hT₁
      · exact datalogStage_mono prog B (le_max_right T₁ T₂) b'.rel (hT₂ b' hb')
  obtain ⟨T, hT⟩ := hstage C.idbBody hid
  cases hhead : C.head with
  | some a =>
    simp only [Option.elim_some]
    refine Set.mem_iUnion.2 ⟨T + 1, Or.inr ⟨C, hC, a, hhead, rfl, v, hed, hT, ?_⟩⟩
    ext j; rfl
  | none =>
    simp only [Option.elim_none]
    have hLift : ∀ {A₁ A₂ : Finset B} (hsub : A₁ ⊆ A₂) {k : ℕ} {j : prog.Var}
        {y : Fin (prog.arity j) → relSub (L := L) (A₁ : Set B)},
        y ∈ datalogStage prog (relSub (L := L) (A₁ : Set B)) k j →
        (fun r => (⟨(y r).val, hsub (y r).property⟩ : relSub (L := L) (A₂ : Set B))) ∈
          datalogStage prog (relSub (L := L) (A₂ : Set B)) k j := by
      intro A₁ A₂ hsub k
      induction k with
      | zero => intro _ _ h; exact False.elim h
      | succ k ihk =>
        intro j y hy
        rcases hy with hyP | ⟨C'', hC'', a'', hh'', rfl, v'', he'', hi'', rfl⟩
        · exact Or.inl (ihk hyP)
        · refine Or.inr ⟨C'', hC'', a'', hh'', rfl,
            fun r => ⟨(v'' r).val, hsub (v'' r).property⟩,
            fun e he => (DatalogAtom.holds_iff e _).2 ((DatalogAtom.holds_iff e v'').1 (he'' e he)),
            fun b'' hb'' => ihk (hi'' b'' hb''), ?_⟩
          ext r; rfl
    have hfinList : ∀ {t k : ℕ} {v' : Fin k → B}
        (hStep : ∀ (i : prog.Var) (x : Fin (prog.arity i) → B),
          x ∈ datalogStage prog B t i →
          ∃ (S : Finset B) (hSx : ∀ j, x j ∈ S),
            (fun j => (⟨x j, hSx j⟩ : relSub (L := L) (S : Set B))) ∈
              datalogStage prog (relSub (L := L) (S : Set B)) t i)
        (bs : List (ESO.Horn.Atom prog.arity (Fin k))),
        (∀ b ∈ bs, b.Holds (datalogStage prog B t) v') →
        ∃ (S : Finset B) (hSv : ∀ j : Fin k, v' j ∈ S),
          ∀ b ∈ bs, b.Holds (datalogStage prog (relSub (L := L) (S : Set B)) t)
            (fun j => ⟨v' j, hSv j⟩) := by
      intro t k v' hStep bs
      induction bs with
      | nil =>
        intro _; classical
        exact ⟨Finset.univ.image v', fun j => Finset.mem_image_of_mem v' (Finset.mem_univ j),
          fun _ h => (List.not_mem_nil h).elim⟩
      | cons b bs ihbs =>
        intro hall
        obtain ⟨S₁, _, hS₁d⟩ := hStep b.rel (v' ∘ b.args) (hall b (List.mem_cons_self ..))
        obtain ⟨S₂, hS₂v, hS₂d⟩ := ihbs fun b' hb' => hall b' (List.mem_cons_of_mem _ hb')
        classical
        let S := S₁ ∪ S₂
        refine ⟨S, fun j => Finset.mem_union_right S₁ (hS₂v j), fun b' hb' => ?_⟩
        rcases List.mem_cons.1 hb' with rfl | hb'
        · have hl := hLift (Finset.subset_union_left (s₁ := S₁) (s₂ := S₂)) hS₁d
          simpa [ESO.Horn.Atom.Holds, S, Function.comp_def] using hl
        · have hl := hLift (Finset.subset_union_right (s₁ := S₁) (s₂ := S₂)) (hS₂d b' hb')
          simpa [ESO.Horn.Atom.Holds, S, Function.comp_def] using hl
    have hfinDer : ∀ (t : ℕ) (i : prog.Var) (x : Fin (prog.arity i) → B),
        x ∈ datalogStage prog B t i →
        ∃ (S : Finset B) (hSx : ∀ j, x j ∈ S),
          (fun j => (⟨x j, hSx j⟩ : relSub (L := L) (S : Set B))) ∈
            datalogStage prog (relSub (L := L) (S : Set B)) t i := by
      intro t
      induction t with
      | zero => intro _ _ h; exact False.elim h
      | succ t ih =>
        intro i x hx
        rcases hx with hxPrev | ⟨C', hC', a, hhead', rfl, v', hed', hid', rfl⟩
        · obtain ⟨S, hSx, hDer⟩ := ih i x hxPrev
          exact ⟨S, hSx, Or.inl hDer⟩
        · obtain ⟨S, hSv, hSd⟩ := hfinList ih C'.idbBody hid'
          refine ⟨S, fun j => hSv (a.args j),
            Or.inr ⟨C', hC', a, hhead', rfl, fun j => ⟨v' j, hSv j⟩,
              fun e he =>
                (DatalogAtom.holds_iff e _).2 ((DatalogAtom.holds_iff e v').1 (hed' e he)),
              hSd, ?_⟩⟩
          ext j; rfl
    classical
    obtain ⟨S₀, hS₀v, hS₀d⟩ := hfinList (hfinDer T) C.idbBody hT
    obtain ⟨b₀⟩ := ‹Nonempty B›
    let S : Finset B := insert b₀ S₀
    have hSub : S₀ ⊆ S := Finset.subset_insert b₀ S₀
    have hSne : S.Nonempty := ⟨b₀, Finset.mem_insert_self b₀ S₀⟩
    have hSv : ∀ j : Fin C.width, v j ∈ S := fun j => hSub (hS₀v j)
    have hSd : ∀ b ∈ C.idbBody,
        b.Holds (datalogStage prog (relSub (L := L) (S : Set B)) T)
          (fun j => ⟨v j, hSv j⟩) := fun b hb => by
      simpa [ESO.Horn.Atom.Holds, Function.comp_def] using hLift hSub (hS₀d b hb)
    have : Nonempty (relSub (L := L) (S : Set B)) := hSne.to_subtype
    have : Finite (relSub (L := L) (S : Set B)) := S.finite_toSet.to_subtype
    have hRealS : prog.RealizeSNP (relSub (L := L) (S : Set B)) :=
      hFin (relSub (L := L) (S : Set B))
    obtain ⟨RS, hRS⟩ := (DatalogProgram.realizeSNP_iff prog _).1 hRealS
    have hCfail := (DatalogRule.holds_iff C RS).1 (hRS C hC)
      (fun j => ⟨v j, hSv j⟩)
      (fun a ha => (DatalogAtom.holds_iff a _).2 ((DatalogAtom.holds_iff a v).1 (hed a ha)))
      fun b hb => datalogStage_sub_of_holds prog _ RS hRS T b.rel (hSd b hb)
    rw [hhead] at hCfail
    exact hCfail

/-- An existential `W`-pebble winning family of partial homomorphisms from `M` to `B`. -/
structure PebbleFamily (L : Language.{u, v}) (W : ℕ) (M B : Type*) [L.Structure M] [L.Structure B]
    where
  /-- Membership predicate on pairs `(S, h)` (`h` is only inspected on `S`). -/
  mem : Finset M → (M → B) → Prop
  /-- Invariance under modifying `h` outside `S`. -/
  congr : ∀ {S : Finset M} {h₁ h₂ : M → B}, (∀ x ∈ S, h₁ x = h₂ x) → mem S h₁ → mem S h₂
  /-- The empty partial map belongs to the family. -/
  empty_mem : ∃ h : M → B, mem ∅ h
  /-- Every `(S, h)` in the family has `|S| ≤ W`. -/
  card_le : ∀ {S h}, mem S h → S.card ≤ W
  /-- Every `(S, h)` in the family is a partial homomorphism on `S`. -/
  isPartialHom : ∀ {S h}, mem S h → ∀ {r} (R : L.Relations r) (x : Fin r → M),
    (∀ i, x i ∈ S) → RelMap R x → RelMap R (h ∘ x)
  /-- Downward closure under subsets. -/
  down : ∀ {S T : Finset M} {h}, mem S h → T ⊆ S → mem T h
  /-- One-element extension property whenever `|S| < W`. -/
  forth : ∀ [DecidableEq M] {S : Finset M} {h}, mem S h → S.card < W → ∀ x : M,
    ∃ h' : M → B, (∀ y ∈ S, h' y = h y) ∧ mem (insert x S) h'

private theorem PebbleFamily.forth_finset {W : ℕ} {M B : Type*} [L.Structure M] [L.Structure B]
    [DecidableEq M] (H : PebbleFamily L W M B) {S T : Finset M} {h : M → B}
    (hS : H.mem S h) (hcard : (S ∪ T).card ≤ W) :
    ∃ h' : M → B, (∀ y ∈ S, h' y = h y) ∧ H.mem (S ∪ T) h' := by
  induction T using Finset.induction_on generalizing S h with
  | empty => exact ⟨h, fun _ _ => rfl, by simpa using hS⟩
  | @insert x T hxT ih =>
    by_cases hxS : x ∈ S
    · have hEq : S ∪ insert x T = S ∪ T := by
        ext y; simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (h | rfl | h)
          · exact Or.inl h
          · exact Or.inl hxS
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
      rw [hEq] at hcard ⊢
      exact ih hS hcard
    · have hcardST : (S ∪ T).card < W := by
        have hEq : S ∪ insert x T = insert x (S ∪ T) := by
          ext y; simp only [Finset.mem_union, Finset.mem_insert]; tauto
        have hxNot : x ∉ S ∪ T := fun hm => (Finset.mem_union.1 hm).elim hxS hxT
        rw [hEq, Finset.card_insert_of_notMem hxNot] at hcard
        omega
      obtain ⟨h₁, h₁Eq, h₁Mem⟩ := ih hS (Nat.le_of_lt hcardST)
      obtain ⟨h₂, h₂Eq, h₂Mem⟩ := H.forth h₁Mem hcardST x
      have hEq : insert x (S ∪ T) = S ∪ insert x T := by
        ext y; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      refine ⟨h₂, fun y hy => ?_, hEq ▸ h₂Mem⟩
      rw [h₂Eq y (Finset.mem_union_left T hy), h₁Eq y hy]

/-- Existential `W`-pebble game preservation for width-`W` Datalog programs. -/
theorem datalog_realizeSNP_of_pebbleFamily {W : ℕ} {M B : Type*} [L.Structure M] [L.Structure B]
    (prog : DatalogProgram L) (hW : prog.maxWidth ≤ W)
    (H : PebbleFamily L W M B) (hB : prog.RealizeSNP B) :
    prog.RealizeSNP M := by
  classical
  obtain ⟨RB, hRB⟩ := (DatalogProgram.realizeSNP_iff prog B).1 hB
  let RM : ∀ i : prog.Var, Set (Fin (prog.arity i) → M) := fun i =>
    {t | ∀ (S : Finset M) (h : M → B), H.mem S h → (∀ j, t j ∈ S) → (h ∘ t) ∈ RB i}
  refine (DatalogProgram.realizeSNP_iff prog M).2
    ⟨RM, fun C hC => (DatalogRule.holds_iff C RM).2 fun v hed hid => ?_⟩
  let T : Finset M := Finset.univ.image v
  have hTcard : T.card ≤ W := by
    calc T.card ≤ (Finset.univ : Finset (Fin C.width)).card := Finset.card_image_le
      _ = C.width := Fintype.card_fin C.width
      _ ≤ prog.maxWidth := prog.width_le_maxWidth hC
      _ ≤ W := hW
  have hHeadB : ∀ {S' : Finset M} {h' : M → B},
      H.mem S' h' → (∀ j : Fin C.width, v j ∈ S') →
      C.head.elim False fun h => h.Holds RB (h' ∘ v) := fun {S' h'} h'Mem hSub => by
    have hedB : ∀ e ∈ C.edbBody, e.Holds (h' ∘ v) := fun e he => by
      have hrel := H.isPartialHom h'Mem e.rel (v ∘ e.args) (fun j => hSub (e.args j))
        ((DatalogAtom.holds_iff e v).1 (hed e he))
      exact (DatalogAtom.holds_iff e (h' ∘ v)).2 (by simpa [Function.comp_assoc] using hrel)
    have hidB : ∀ b ∈ C.idbBody, b.Holds RB (h' ∘ v) := fun b hb => by
      have hbM := hid b hb S' h' h'Mem (fun j => hSub (b.args j))
      simpa [ESO.Horn.Atom.Holds, Function.comp_assoc] using hbM
    exact (DatalogRule.holds_iff C RB).1 (hRB C hC) (h' ∘ v) hedB hidB
  cases hhead : C.head with
  | none =>
    simp only [Option.elim_none]
    obtain ⟨h₀, h₀Mem⟩ := H.empty_mem
    obtain ⟨h', _, h'Mem⟩ := H.forth_finset h₀Mem (by simpa using hTcard)
    have hfail := hHeadB h'Mem fun j =>
      Finset.mem_union_right ∅ (Finset.mem_image_of_mem v (Finset.mem_univ j))
    rwa [hhead] at hfail
  | some a =>
    simp only [Option.elim_some, ESO.Horn.Atom.Holds, RM, Set.mem_ofPred_eq]
    intro S h hS haSub
    let S₀ : Finset M := S ∩ T
    have hUnion : S₀ ∪ T = T := Finset.union_eq_right.2 Finset.inter_subset_right
    obtain ⟨h', h'Eq, h'Mem⟩ :=
      H.forth_finset (H.down hS Finset.inter_subset_left) (by rw [hUnion]; exact hTcard)
    rw [hUnion] at h'Mem
    have hTsub : ∀ j : Fin C.width, v j ∈ T := fun j =>
      Finset.mem_image_of_mem v (Finset.mem_univ j)
    have hres := hHeadB h'Mem hTsub
    rw [hhead] at hres
    simp only [Option.elim_some, ESO.Horn.Atom.Holds] at hres
    have hEqComp : h ∘ (v ∘ a.args) = (h' ∘ v) ∘ a.args := by
      ext j
      exact (h'Eq (v (a.args j)) (Finset.mem_inter.2 ⟨haSub j, hTsub (a.args j)⟩)).symm
    rwa [hEqComp]

end PebblePreservation

end Cslib.Logic.ESO.Horn.PebbleGame
