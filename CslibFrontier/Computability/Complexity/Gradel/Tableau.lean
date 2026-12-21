/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.ImmermanVardi.Tableau.Step
public import CslibFrontier.Logics.FirstOrder.Ordered.Constants
public import CslibFrontier.Logics.SecondOrder.Horn
import CslibFrontier.Computability.Complexity.ImmermanVardi.Tableau.FixedPoint
import CslibFrontier.Foundations.Data.Fin.VecNotation
import CslibFrontier.Logics.FirstOrder.Ordered.BitArithmetic
import CslibFrontier.Tactic.FirstOrder.Simp

/-!
# Deterministic polynomial-time tableaux as SO∃-Horn sentences

Given a deterministic native multi-tape Turing machine `tm` and first-order formulas `inputFormula`
interpreting the three input-tape symbols over `Ordered.language L`, this module constructs a single
uniform SO∃-Horn sentence `acceptanceHornSentence L tm inputFormula` over `Ordered.language L`.

Its definite clauses mirror the positive local rules `ImmermanVardi.Tableau.rowStep` and initial
configuration `ImmermanVardi.Tableau.initial`, using auxiliary relation variables for positive
work-tape reads, running situations, head-elsewhere witnesses, and clamped/signed head predecessor
positions. On any finite ordered domain `Fin B` (`2 ≤ B`) large enough to hold the input plus both
endmarkers (`input.length + 1 < B`), the `.tag` relations in the sentence's least model equal the
exact run rows `row (tm.runFrom (tm.initCfg input) t.val)`. Goal clauses at the maximum time `B - 1`
forbid every non-halted control state `some s` and every output view other than `OutView.one true`,
so the sentence holds on `Fin B` iff `tm` has halted with output `[true]` by step `B - 1`.

## Main definitions

* `Cslib.Complexity.Gradel.Tableau.TableauVar`: binary relation variables of the Horn tableau
  sentence.
* `Cslib.Complexity.Gradel.Tableau.acceptanceHornSentence`: uniform SO∃-Horn sentence expressing
  bounded deterministic machine acceptance.

## Main results

* `Cslib.Complexity.Gradel.Tableau.realize_acceptanceHornSentence`: the sentence holds on `Fin B`
  iff the machine halts with output `[true]` within `B - 1` steps.

## References

* [E. Grädel, *Finite Model Theory and Descriptive Complexity*][Gradel2007], Theorem 3.2.18
  (p. 148), encoding polynomial-time deterministic computation tableaux by Horn clauses.
* [E. Grädel, *Capturing complexity classes by fragments of second-order logic*][Gradel1992],
  for the SO∃-Horn characterization of polynomial time. Section and theorem locators are
  unverified.
-/

public section

namespace Cslib.Complexity.Gradel.Tableau

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Feature
open FirstOrder Language
open Cslib.Logic
open Cslib.Logic.FO
open Cslib.Complexity.ImmermanVardi.Tableau

/-- Binary relation variables of the deterministic computation tableau in SO∃-Horn form.
All variables have arity `2` (`(time, pos)`), ignoring the position coordinate on global features
such as `.read`, `.state`, and `.out`. -/
inductive TableauVar (m : ℕ) (State : Type) where
  /-- Basic row feature `q` at `(time, pos)`. -/
  | tag (q : Tag m State)
  /-- Positive work-head read witness `read R i s` at `(time, _)`. -/
  | read (i : Fin m) (s : Option Bool)
  /-- Positive running-situation witness `situation input R y a` at `(time, pos)`. -/
  | sit (y : Situation m State)
  /-- Positive head-elsewhere witness `elsewhere R i sign a` at `(time, pos)`. -/
  | elsewhere (i : Fin m) (sign : Bool)
  /-- Input-head predecessor `inputPrev input R d a` at `(time, pos)`. -/
  | inPrev (d : SignType)
  /-- Work-head predecessor `headPrev R i sign d a` at `(time, pos)`. -/
  | headPrev (i : Fin m) (sign : Bool) (d : SignType)

private def signTypeEquiv : SignType ≃ Fin 3 where
  toFun
    | .zero => 0
    | .neg => 1
    | .pos => 2
  invFun
    | ⟨0, _⟩ => .zero
    | ⟨1, _⟩ => .neg
    | ⟨2, _⟩ => .pos
  left_inv d := by cases d <;> rfl
  right_inv
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl

private instance : Finite SignType := Finite.of_equiv (Fin 3) signTypeEquiv.symm

private def tableauVarEquiv {m : ℕ} {State : Type} :
    TableauVar m State ≃
      Tag m State ⊕ (Fin m × Option Bool) ⊕ Situation m State ⊕
        (Fin m × Bool) ⊕ SignType ⊕ (Fin m × Bool × SignType) where
  toFun
    | .tag q => .inl q
    | .read i s => .inr (.inl (i, s))
    | .sit y => .inr (.inr (.inl y))
    | .elsewhere i sign => .inr (.inr (.inr (.inl (i, sign))))
    | .inPrev d => .inr (.inr (.inr (.inr (.inl d))))
    | .headPrev i sign d => .inr (.inr (.inr (.inr (.inr (i, sign, d)))))
  invFun
    | .inl q => .tag q
    | .inr (.inl (i, s)) => .read i s
    | .inr (.inr (.inl y)) => .sit y
    | .inr (.inr (.inr (.inl (i, sign)))) => .elsewhere i sign
    | .inr (.inr (.inr (.inr (.inl d)))) => .inPrev d
    | .inr (.inr (.inr (.inr (.inr (i, sign, d))))) => .headPrev i sign d
  left_inv v := by cases v <;> rfl
  right_inv x := by
    rcases x with q | ⟨i, s⟩ | y | ⟨i, sign⟩ | d | ⟨i, sign, d⟩ <;> rfl

instance {m : ℕ} {State : Type} [Finite State] : Finite (TableauVar m State) := by
  let _ := Fintype.ofFinite State
  exact Finite.of_equiv _ tableauVarEquiv.symm

private noncomputable def univList (α : Type) [Fintype α] : List α :=
  (Finset.univ : Finset α).toList

private theorem mem_univList {α : Type} [Fintype α] (x : α) : x ∈ univList α :=
  Finset.mem_toList.mpr (Finset.mem_univ x)

private def signs : List SignType := [.zero, .neg, .pos]

private theorem mem_signs (d : SignType) : d ∈ signs := by
  cases d <;> decide

private def rejectViews : List OutView := [.empty, .one false, .many]

private theorem mem_rejectViews_iff (o : OutView) : o ∈ rejectViews ↔ o ≠ .one true := by
  rcases o with _ | (_ | _) | _ <;> decide

/-! ### Guards and atoms -/

section Syntax

variable (L : Language) {m : ℕ} {State : Type}

private noncomputable abbrev zeroGuard {w : ℕ} (a : Fin w) : (Ordered.language L).Formula (Fin w) :=
  Ordered.natEq L 0 (.var a)

private noncomputable abbrev oneGuard {w : ℕ} (a : Fin w) : (Ordered.language L).Formula (Fin w) :=
  Ordered.natEq L 1 (.var a)

private noncomputable abbrev succGuard {w : ℕ} (a b : Fin w) :
    (Ordered.language L).Formula (Fin w) :=
  Ordered.addEq L (.var a) (Ordered.one L) (.var b)

private abbrev maxGuard {w : ℕ} (a : Fin w) : (Ordered.language L).Formula (Fin w) :=
  Term.equal (.var a) (Ordered.max L)

private abbrev inputGuard {L : Language}
    (inputFormula : Option Bool → (Ordered.language L).Formula (Fin 1))
    {w : ℕ} (s : Option Bool) (a : Fin w) : (Ordered.language L).Formula (Fin w) :=
  (inputFormula s).relabel fun _ => a

private abbrev TAtom (m : ℕ) (State : Type) (w : ℕ) :=
  ESO.Horn.Atom (fun _ : TableauVar m State => 2) (Fin w)

private abbrev TClause (L : Language) (m : ℕ) (State : Type) :=
  ESO.Horn.Clause (Ordered.language L) (fun _ : TableauVar m State => 2)

private abbrev tagAtom {w : ℕ} (q : Tag m State) (t a : Fin w) : TAtom m State w :=
  ⟨.tag q, ![t, a]⟩

private abbrev readAtom {w : ℕ} (i : Fin m) (s : Option Bool) (t : Fin w) : TAtom m State w :=
  ⟨.read i s, ![t, t]⟩

private abbrev sitAtom {w : ℕ} (y : Situation m State) (t a : Fin w) : TAtom m State w :=
  ⟨.sit y, ![t, a]⟩

private abbrev elsewhereAtom {w : ℕ} (i : Fin m) (sign : Bool) (t a : Fin w) : TAtom m State w :=
  ⟨.elsewhere i sign, ![t, a]⟩

private abbrev inPrevAtom {w : ℕ} (d : SignType) (t a : Fin w) : TAtom m State w :=
  ⟨.inPrev d, ![t, a]⟩

private abbrev headPrevAtom {w : ℕ} (i : Fin m) (sign : Bool) (d : SignType) (t a : Fin w) :
    TAtom m State w :=
  ⟨.headPrev i sign d, ![t, a]⟩

/-! ### Clauses -/

private def readClausesFor (i : Fin m) (s : Option Bool) : List (TClause L m State) :=
  [⟨2, ⊤, [tagAtom (.head i true) 0 1, tagAtom (.cell i true s) 0 1], some (readAtom i s 0)⟩,
   ⟨2, ⊤, [tagAtom (.head i false) 0 1, tagAtom (.cell i false s) 0 1], some (readAtom i s 0)⟩]

private abbrev sitClauseFor
    (inputFormula : Option Bool → (Ordered.language L).Formula (Fin 1)) :
    Situation m State → TClause L m State
  | ⟨qy, inSym, workSyms⟩ =>
    ⟨3, inputGuard inputFormula inSym 2,
      tagAtom (.state (some qy)) 0 1 :: tagAtom .inPos 0 2 ::
        (List.finRange m).map (fun i => readAtom i (workSyms i) 0),
      some (sitAtom ⟨qy, inSym, workSyms⟩ 0 1)⟩

private noncomputable def elsewhereClausesFor (i : Fin m) (sign : Bool) :
    List (TClause L m State) :=
  [⟨3, ∼(Term.equal (.var 2) (.var 1)), [tagAtom (.head i sign) 0 2],
      some (elsewhereAtom i sign 0 1)⟩,
   ⟨3, ∼(zeroGuard L 2 ⊓ zeroGuard L 1), [tagAtom (.head i (!sign)) 0 2],
      some (elsewhereAtom i sign 0 1)⟩]

private noncomputable def inPrevClausesFor
    (inputFormula : Option Bool → (Ordered.language L).Formula (Fin 1)) :
    SignType → List (TClause L m State)
  | .zero =>
    [⟨2, ⊤, [tagAtom .inPos 0 1], some (inPrevAtom .zero 0 1)⟩]
  | .neg =>
    [⟨2, zeroGuard L 1, [tagAtom .inPos 0 1], some (inPrevAtom .neg 0 1)⟩,
     ⟨3, succGuard L 1 2, [tagAtom .inPos 0 2], some (inPrevAtom .neg 0 1)⟩]
  | .pos =>
    [⟨2, ∼(zeroGuard L 1) ⊓ inputGuard inputFormula none 1,
        [tagAtom .inPos 0 1], some (inPrevAtom .pos 0 1)⟩,
     ⟨3, succGuard L 2 1 ⊓ (zeroGuard L 2 ⊔ ∼(inputGuard inputFormula none 2)),
        [tagAtom .inPos 0 2], some (inPrevAtom .pos 0 1)⟩]

private noncomputable def headPrevClausesFor (i : Fin m) (sign : Bool) (d : SignType) :
    List (TClause L m State) :=
  match (if sign then d else -d) with
  | .zero =>
    [⟨2, ⊤, [tagAtom (.head i sign) 0 1], some (headPrevAtom i sign d 0 1)⟩]
  | .neg =>
    [⟨3, succGuard L 1 2, [tagAtom (.head i sign) 0 2], some (headPrevAtom i sign d 0 1)⟩]
  | .pos =>
    [⟨3, zeroGuard L 1 ⊓ oneGuard L 2, [tagAtom (.head i (!sign)) 0 2],
        some (headPrevAtom i sign d 0 1)⟩,
     ⟨3, succGuard L 2 1, [tagAtom (.head i sign) 0 2], some (headPrevAtom i sign d 0 1)⟩]

private noncomputable def initClausesFor [DecidableEq State]
    (tm : MultiTapeTM m Bool State) : Tag m State → List (TClause L m State)
  | .state q =>
    if q = some tm.q₀ then [⟨2, zeroGuard L 0, [], some (tagAtom (.state q) 0 1)⟩] else []
  | .out o =>
    if o = .empty then [⟨2, zeroGuard L 0, [], some (tagAtom (.out o) 0 1)⟩] else []
  | .inPos =>
    [⟨2, zeroGuard L 0 ⊓ oneGuard L 1, [], some (tagAtom .inPos 0 1)⟩]
  | .head i sign =>
    [⟨2, zeroGuard L 0 ⊓ zeroGuard L 1, [], some (tagAtom (.head i sign) 0 1)⟩]
  | .cell i sign s =>
    if s = none then [⟨2, zeroGuard L 0, [], some (tagAtom (.cell i sign s) 0 1)⟩] else []

private noncomputable def stepBodies [Fintype State] [DecidableEq State]
    (tm : MultiTapeTM m Bool State) : Tag m State → List (List (TAtom m State 3))
  | .state q =>
    (if q = none then [ [tagAtom (.state none) 0 2] ] else []) ++
      ((univList (Situation m State)).filter fun y => decide ((tm.actionOf y).state = q)).map
        fun y => [sitAtom y 0 2]
  | .out o =>
    [tagAtom (.state none) 0 2, tagAtom (.out o) 0 2] ::
      ((univList (Situation m State × OutView)).filter fun p =>
          let ⟨y, o'⟩ := p
          decide (o'.push (tm.actionOf y).output = o)).map
        fun p =>
          let ⟨y, o'⟩ := p
          [sitAtom y 0 2, tagAtom (.out o') 0 2]
  | .inPos =>
    [tagAtom (.state none) 0 2, tagAtom .inPos 0 2] ::
      (univList (Situation m State)).map fun y =>
        [sitAtom y 0 2, inPrevAtom (tm.actionOf y).inputTape 0 2]
  | .head i sign =>
    [tagAtom (.state none) 0 2, tagAtom (.head i sign) 0 2] ::
      (univList (Situation m State)).map fun y =>
        let ⟨_, dir⟩ := (tm.actionOf y).workTapes i
        [sitAtom y 0 2, headPrevAtom i sign dir 0 2]
  | .cell i sign s =>
    [tagAtom (.cell i sign s) 0 2, tagAtom (.state none) 0 2] ::
      [tagAtom (.cell i sign s) 0 2, elsewhereAtom i sign 0 2] ::
      ((univList (Situation m State × Option Bool)).filter fun p =>
          let ⟨y, s'⟩ := p
          let ⟨writeSym, _⟩ := (tm.actionOf y).workTapes i
          decide (writeSym.getD s' = s)).map
        fun p =>
          let ⟨y, s'⟩ := p
          [sitAtom y 0 2, tagAtom (.head i sign) 0 2, tagAtom (.cell i sign s') 0 2]

private noncomputable def stepClausesFor [Fintype State] [DecidableEq State]
    (tm : MultiTapeTM m Bool State) (q : Tag m State) : List (TClause L m State) :=
  (stepBodies tm q).map fun body => ⟨3, succGuard L 0 1, body, some (tagAtom q 1 2)⟩

private noncomputable def definiteClauses [Fintype State] [DecidableEq State]
    (tm : MultiTapeTM m Bool State)
    (inputFormula : Option Bool → (Ordered.language L).Formula (Fin 1)) :
    List (TClause L m State) :=
  ((univList (Fin m × Option Bool)).flatMap fun ⟨i, s⟩ => readClausesFor L i s) ++
  ((univList (Situation m State)).map (sitClauseFor L inputFormula)) ++
  ((univList (Fin m × Bool)).flatMap fun ⟨i, sign⟩ => elsewhereClausesFor L i sign) ++
  (signs.flatMap (inPrevClausesFor L inputFormula)) ++
  ((univList (Fin m × Bool)).flatMap fun ⟨i, sign⟩ =>
    signs.flatMap fun d => headPrevClausesFor L i sign d) ++
  ((univList (Tag m State)).flatMap (initClausesFor L tm)) ++
  ((univList (Tag m State)).flatMap (stepClausesFor L tm))

private noncomputable def goalClauses [Fintype State] : List (TClause L m State) :=
  ((univList State).map fun s =>
      ⟨1, maxGuard L 0, [tagAtom (.state (some s)) 0 0], none⟩) ++
    (rejectViews.map fun o =>
      ⟨1, maxGuard L 0, [tagAtom (.out o) 0 0], none⟩)

private noncomputable abbrev tableauSentence [Fintype State] [DecidableEq State]
    (tm : MultiTapeTM m Bool State)
    (inputFormula : Option Bool → (Ordered.language L).Formula (Fin 1)) :
    ESO.Horn.Sentence (Ordered.language L) where
  Var := TableauVar m State
  arity := fun _ => 2
  clauses := definiteClauses L tm inputFormula ++ goalClauses L

/-- Uniform SO∃-Horn sentence over `Ordered.language L` expressing that `tm` halts with output
`[true]` by the maximum element of the domain. -/
noncomputable def acceptanceHornSentence [Fintype State] [DecidableEq State]
    (tm : MultiTapeTM m Bool State)
    (inputFormula : Option Bool → (Ordered.language L).Formula (Fin 1)) :
    ESO.Horn.Sentence (Ordered.language L) :=
  tableauSentence L tm inputFormula

end Syntax

/-! ### Semantics and least-model characterization -/

section Semantics

variable {L : Language} {B : ℕ} {m : ℕ} {State : Type}

private abbrev Model (m : ℕ) (State : Type) (B : ℕ) :=
  TableauVar m State → Set (Fin 2 → Fin B)

private abbrev rowOf (R : Model m State B) (t : Fin B) : Row m State B :=
  fun q a => ![t, a] ∈ R (.tag q)

private theorem holds_mkAtom {w : ℕ} (r : TableauVar m State) (t a : Fin w)
    (R : Model m State B) (v : Fin w → Fin B) :
    (⟨r, ![t, a]⟩ : TAtom m State w).Holds R v ↔ ![v t, v a] ∈ R r := by
  simp only [ESO.Horn.Atom.Holds, Matrix.comp_vecCons, Matrix.comp_vecEmpty]

private theorem goalClause_head_none [Fintype State] {C : TClause L m State}
    (hC : C ∈ goalClauses (m := m) (State := State) L) : C.head = none := by
  simp only [goalClauses, List.mem_append, List.mem_map] at hC
  rcases hC with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

private def targetRow (tm : MultiTapeTM m Bool State) (input : List Bool) (t : Fin B) :
    Row m State B :=
  row (tm.runFrom (tm.initCfg input) t.val)

private def targetModel (B : ℕ) (tm : MultiTapeTM m Bool State) (input : List Bool) :
    Model m State B
  | .tag q => {v : Fin 2 → Fin B | targetRow tm input (v 0) q (v 1)}
  | .read i s => {v : Fin 2 → Fin B | ImmermanVardi.Tableau.read (targetRow tm input (v 0)) i s}
  | .sit y => {v : Fin 2 → Fin B | situation input (targetRow tm input (v 0)) y (v 1)}
  | .elsewhere i sign => {v : Fin 2 → Fin B | elsewhere (targetRow tm input (v 0)) i sign (v 1)}
  | .inPrev d => {v : Fin 2 → Fin B | inputPrev input (targetRow tm input (v 0)) d (v 1)}
  | .headPrev i sign d =>
    {v : Fin 2 → Fin B | headPrev (targetRow tm input (v 0)) i sign d (v 1)}

private def stepBodyHolds (tm : MultiTapeTM m Bool State) (R : Model m State B) :
    Tag m State → Fin B → Fin B → Prop
  | .state q, t, a =>
      (rowOf R t (.state none) a ∧ q = none) ∨
        ∃ y, (tm.actionOf y).state = q ∧ ![t, a] ∈ R (.sit y)
  | .out o, t, a =>
      (rowOf R t (.state none) a ∧ rowOf R t (.out o) a) ∨
        ∃ y o', o'.push (tm.actionOf y).output = o ∧
          ![t, a] ∈ R (.sit y) ∧ rowOf R t (.out o') a
  | .inPos, t, a =>
      (rowOf R t (.state none) a ∧ rowOf R t .inPos a) ∨
        ∃ y, ![t, a] ∈ R (.sit y) ∧ ![t, a] ∈ R (.inPrev (tm.actionOf y).inputTape)
  | .head i sign, t, a =>
      (rowOf R t (.state none) a ∧ rowOf R t (.head i sign) a) ∨
        ∃ y, ![t, a] ∈ R (.sit y) ∧ ![t, a] ∈ R (.headPrev i sign ((tm.actionOf y).workTapes i).2)
  | .cell i sign s, t, a =>
      (rowOf R t (.cell i sign s) a ∧
        (rowOf R t (.state none) a ∨ ![t, a] ∈ R (.elsewhere i sign))) ∨
        ∃ y s', ((tm.actionOf y).workTapes i).1.getD s' = s ∧
          ![t, a] ∈ R (.sit y) ∧ rowOf R t (.head i sign) a ∧ rowOf R t (.cell i sign s') a

variable [L.Structure (Fin B)] [Fact (2 ≤ B)]

private def maxFin (B : ℕ) [Fact (2 ≤ B)] : Fin B :=
  ⟨B - 1, Nat.sub_lt (by have := (Fact.out : 2 ≤ B); omega) (by omega)⟩

private theorem realize_inputGuard
    {inputFormula : Option Bool → (Ordered.language L).Formula (Fin 1)}
    {input : List Bool}
    (hinput : ∀ s (x : Fin B), (inputFormula s).Realize ![x] ↔ inputAt input x.val = s)
    {w : ℕ} (s : Option Bool) (a : Fin w) (v : Fin w → Fin B) :
    (inputGuard inputFormula s a).Realize v ↔ inputAt input (v a).val = s := by
  rw [Formula.realize_relabel, show (v ∘ fun _ : Fin 1 => a) = ![v a] from
    funext fun i => Fin.cases rfl (fun j => j.elim0) i]
  exact hinput s (v a)

/-! #### Exact closure characterization for all definite clauses -/

private theorem holds_readClausesFor_iff (R : Model m State B) (i : Fin m) (s : Option Bool) :
    (∀ C ∈ readClausesFor (State := State) L i s, C.Holds R) ↔
      ∀ t, ImmermanVardi.Tableau.read (rowOf R t) i s → ![t, t] ∈ R (.read i s) := by
  fo_simp [readClausesFor, ESO.Horn.Clause.Holds, holds_mkAtom, ImmermanVardi.Tableau.read,
    List.forall_mem_cons, List.not_mem_nil, Option.elim_some, and_imp]
  exact ⟨fun ⟨h1, h2⟩ t ⟨a, h⟩ =>
      h.elim (fun h => h1 ![t, a] h.1 h.2) (fun h => h2 ![t, a] h.1 h.2),
    fun h => ⟨fun v h1 h2 => h (v 0) ⟨v 1, .inl ⟨h1, h2⟩⟩,
      fun v h1 h2 => h (v 0) ⟨v 1, .inr ⟨h1, h2⟩⟩⟩⟩

private theorem holds_sitClauseFor_iff
    {inputFormula : Option Bool → (Ordered.language L).Formula (Fin 1)} {input : List Bool}
    (hinput : ∀ s (x : Fin B), (inputFormula s).Realize ![x] ↔ inputAt input x.val = s)
    (R : Model m State B) (y : Situation m State) :
    (sitClauseFor L inputFormula y).Holds R ↔
      ∀ t a, rowOf R t (.state (some y.state)) a →
        (∃ j, rowOf R t .inPos j ∧ inputAt input j.val = y.inputSymbol) →
        (∀ i, ![t, t] ∈ R (.read i (y.workTapeSymbols i))) → ![t, a] ∈ R (.sit y) := by
  rcases y with ⟨qy, inSym, workSyms⟩
  fo_simp [sitClauseFor, ESO.Horn.Clause.Holds, realize_inputGuard hinput, holds_mkAtom,
    List.forall_mem_cons, List.forall_mem_map, List.mem_finRange, Option.elim_some, and_imp]
  exact ⟨fun h t a hs ⟨j, hp, hi⟩ hr => h ![t, a, j] hi hs hp hr,
    fun h v hi hs hp hr => h (v 0) (v 1) hs ⟨v 2, hp, hi⟩ hr⟩

private theorem holds_elsewhereClausesFor_iff (R : Model m State B) (i : Fin m) (sign : Bool) :
    (∀ C ∈ elsewhereClausesFor (State := State) L i sign, C.Holds R) ↔
      ∀ t a, elsewhere (rowOf R t) i sign a → ![t, a] ∈ R (.elsewhere i sign) := by
  fo_simp [elsewhereClausesFor, ESO.Horn.Clause.Holds, holds_mkAtom, elsewhere,
    List.forall_mem_cons, List.not_mem_nil, Option.elim_some]
  exact ⟨fun ⟨h1, h2⟩ t a ⟨b, h⟩ =>
      h.elim (fun h => h1 ![t, a, b] h.2 h.1) (fun h => h2 ![t, a, b] h.2 h.1),
    fun h => ⟨fun v hg hb => h (v 0) (v 1) ⟨v 2, .inl ⟨hb, hg⟩⟩,
      fun v hg hb => h (v 0) (v 1) ⟨v 2, .inr ⟨hb, hg⟩⟩⟩⟩

private theorem holds_inPrevClausesFor_iff
    {inputFormula : Option Bool → (Ordered.language L).Formula (Fin 1)} {input : List Bool}
    (hinput : ∀ s (x : Fin B), (inputFormula s).Realize ![x] ↔ inputAt input x.val = s)
    (R : Model m State B) (d : SignType) :
    (∀ C ∈ inPrevClausesFor (m := m) (State := State) L inputFormula d, C.Holds R) ↔
      ∀ t a, inputPrev input (rowOf R t) d a → ![t, a] ∈ R (.inPrev d) := by
  cases d <;>
    fo_simp [inPrevClausesFor, ESO.Horn.Clause.Holds, realize_inputGuard hinput, holds_mkAtom,
      inputPrev, List.forall_mem_cons, List.not_mem_nil, Option.elim_some]
  · exact ⟨fun h t a hp => h ![t, a] hp, fun h v hp => h (v 0) (v 1) hp⟩
  · exact ⟨fun ⟨h1, h2⟩ t a hp =>
        hp.elim (fun h => h1 ![t, a] h.1 h.2) fun ⟨b, h1', h2'⟩ => h2 ![t, a, b] h1' h2',
      fun h => ⟨fun v hg hb => h (v 0) (v 1) (.inl ⟨hg, hb⟩),
        fun v hg hb => h (v 0) (v 1) (.inr ⟨v 2, hg, hb⟩)⟩⟩
  · exact ⟨fun ⟨h1, h2⟩ t a hp =>
        hp.elim (fun ⟨h1', h2', h3'⟩ => h1 ![t, a] ⟨h1', h2'⟩ h3')
          fun ⟨b, h1', h2', h3'⟩ => h2 ![t, a, b] ⟨h1', h3'⟩ h2',
      fun h => ⟨fun v ⟨hg1, hg2⟩ hb => h (v 0) (v 1) (.inl ⟨hg1, hg2, hb⟩),
        fun v ⟨hg1, hg2⟩ hb => h (v 0) (v 1) (.inr ⟨v 2, hg1, hb, hg2⟩)⟩⟩

private theorem holds_headPrevClausesFor_iff (R : Model m State B) (i : Fin m) (sign : Bool)
    (d : SignType) :
    (∀ C ∈ headPrevClausesFor (State := State) L i sign d, C.Holds R) ↔
      ∀ t a, headPrev (rowOf R t) i sign d a → ![t, a] ∈ R (.headPrev i sign d) := by
  unfold headPrevClausesFor headPrev
  generalize (if sign then d else -d) = e
  cases e <;>
    fo_simp [ESO.Horn.Clause.Holds, holds_mkAtom, List.forall_mem_cons, List.not_mem_nil,
      Option.elim_some]
  · exact ⟨fun h t a hp => h ![t, a] hp, fun h v hp => h (v 0) (v 1) hp⟩
  · exact ⟨fun h t a ⟨b, hb, hp⟩ => h ![t, a, b] hb hp,
      fun h v hg hb => h (v 0) (v 1) ⟨v 2, hg, hb⟩⟩
  · exact ⟨fun ⟨h1, h2⟩ t a hp =>
        hp.elim (fun ⟨h0, b, hb, hr⟩ => h1 ![t, a, b] ⟨h0, hb⟩ hr)
          fun ⟨b, hb, hr⟩ => h2 ![t, a, b] hb hr,
      fun h => ⟨fun v ⟨hg1, hg2⟩ hb => h (v 0) (v 1) (.inl ⟨hg1, v 2, hg2, hb⟩),
        fun v hg hb => h (v 0) (v 1) (.inr ⟨v 2, hg, hb⟩)⟩⟩

private theorem holds_initClausesFor_iff [DecidableEq State]
    (tm : MultiTapeTM m Bool State) (R : Model m State B) (q : Tag m State) :
    (∀ C ∈ initClausesFor L tm q, C.Holds R) ↔
      ∀ t a, t.val = 0 → initial tm q a → rowOf R t q a := by
  cases q <;> simp only [initClausesFor, initial] <;> (try split_ifs with h) <;>
    fo_simp [ESO.Horn.Clause.Holds, holds_mkAtom, List.forall_mem_cons, List.not_mem_nil,
      Option.elim_some, *]
  all_goals first
    | exact ⟨fun h t a ht => h ![t, a] ht, fun h v ht => h (v 0) (v 1) ht⟩
    | exact ⟨fun h t a ht ha => h ![t, a] ⟨ht, ha⟩, fun h v ⟨ht, ha⟩ => h (v 0) (v 1) ht ha⟩

variable [Fintype State] [DecidableEq State]

omit [L.Structure (Fin B)] [Fact (2 ≤ B)] in
private theorem definiteClause_isSome
    {tm : MultiTapeTM m Bool State}
    {inputFormula : Option Bool → (Ordered.language L).Formula (Fin 1)}
    {C : TClause L m State} (hC : C ∈ definiteClauses L tm inputFormula) :
    C.head.isSome := by
  simp only [definiteClauses, stepClausesFor, List.mem_append, List.mem_flatMap, List.mem_map] at hC
  rcases hC with ((((((⟨_, _, h⟩ | ⟨⟨_, _, _⟩, _, rfl⟩) | ⟨_, _, h⟩) | ⟨d, _, h⟩) |
    ⟨⟨i, sign⟩, _, d, _, h⟩) | ⟨q, _, h⟩) | ⟨_, _, _, _, rfl⟩)
  · simp only [readClausesFor, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rfl
  · rfl
  · simp only [elsewhereClausesFor, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rfl
  · cases d <;> simp only [inPrevClausesFor, List.mem_cons, List.not_mem_nil, or_false] at h <;>
      rcases h with rfl | rfl <;> rfl
  · unfold headPrevClausesFor at h
    generalize (if sign then d else -d) = e at h
    cases e <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    · exact h ▸ rfl
    · exact h ▸ rfl
    · rcases h with rfl | rfl <;> rfl
  · cases q <;> simp only [initClausesFor] at h <;> (try split_ifs at h) <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;> cases h <;> rfl
  · rfl

omit [L.Structure (Fin B)] [Fact (2 ≤ B)] in
private theorem exists_stepBody_iff (tm : MultiTapeTM m Bool State) (R : Model m State B)
    (q : Tag m State) (v : Fin 3 → Fin B) :
    (∃ body ∈ stepBodies tm q, ∀ x ∈ body, x.Holds R v) ↔ stepBodyHolds tm R q (v 0) (v 2) := by
  cases q with
  | state q' =>
    by_cases hq : q' = none <;>
      simp [stepBodies, stepBodyHolds, hq, mem_univList, holds_mkAtom]
  | _ => simp [stepBodies, stepBodyHolds, mem_univList, holds_mkAtom, and_or_left, or_assoc]

private theorem holds_stepClausesFor_iff (tm : MultiTapeTM m Bool State) (R : Model m State B)
    (q : Tag m State) :
    (∀ C ∈ stepClausesFor L tm q, C.Holds R) ↔
      ∀ t t' a, t.val + 1 = t'.val → stepBodyHolds tm R q t a → rowOf R t' q a := by
  fo_simp [stepClausesFor, ESO.Horn.Clause.Holds, holds_mkAtom, List.forall_mem_map,
    Option.elim_some]
  refine ⟨fun h t t' a ht hs => ?_, fun h body hb v ht hv =>
    h (v 0) (v 1) (v 2) ht ((exists_stepBody_iff tm R q v).mp ⟨body, hb, hv⟩)⟩
  obtain ⟨body, hb, hv⟩ := (exists_stepBody_iff tm R q ![t, t', a]).mpr hs
  exact h body hb ![t, t', a] ht hv

private theorem closed_iff (tm : MultiTapeTM m Bool State)
    {inputFormula : Option Bool → (Ordered.language L).Formula (Fin 1)} {input : List Bool}
    (hinput : ∀ s (x : Fin B), (inputFormula s).Realize ![x] ↔ inputAt input x.val = s)
    (R : Model m State B) :
    (tableauSentence L tm inputFormula).Closed R ↔
      (∀ i s t, ImmermanVardi.Tableau.read (rowOf R t) i s → ![t, t] ∈ R (.read i s)) ∧
      (∀ y t a, rowOf R t (.state (some y.state)) a →
        (∃ j, rowOf R t .inPos j ∧ inputAt input j.val = y.inputSymbol) →
        (∀ i, ![t, t] ∈ R (.read i (y.workTapeSymbols i))) → ![t, a] ∈ R (.sit y)) ∧
      (∀ i sign t a, elsewhere (rowOf R t) i sign a → ![t, a] ∈ R (.elsewhere i sign)) ∧
      (∀ d t a, inputPrev input (rowOf R t) d a → ![t, a] ∈ R (.inPrev d)) ∧
      (∀ i sign d t a, headPrev (rowOf R t) i sign d a → ![t, a] ∈ R (.headPrev i sign d)) ∧
      (∀ q t a, t.val = 0 → initial tm q a → rowOf R t q a) ∧
      (∀ q t t' a, t.val + 1 = t'.val → stepBodyHolds tm R q t a → rowOf R t' q a) := by
  have hdef : (tableauSentence L tm inputFormula).Closed R ↔
      ∀ C ∈ definiteClauses L tm inputFormula, C.Holds R :=
    ⟨fun h C hC => h C (List.mem_append_left _ hC) (definiteClause_isSome hC),
      fun h C hC hs => (List.mem_append.mp hC).elim (h C)
        fun hg => by simp [goalClause_head_none hg] at hs⟩
  rw [hdef]
  simp only [definiteClauses, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map,
    mem_univList, mem_signs, true_implies, Prod.forall, holds_readClausesFor_iff,
    holds_sitClauseFor_iff hinput, holds_elsewhereClausesFor_iff, holds_inPrevClausesFor_iff hinput,
    holds_headPrevClausesFor_iff, holds_initClausesFor_iff, holds_stepClausesFor_iff, and_assoc]

/-! #### Soundness and completeness of the least model -/

private theorem closed_targetModel (tm : MultiTapeTM m Bool State)
    {inputFormula : Option Bool → (Ordered.language L).Formula (Fin 1)} {input : List Bool}
    (hinput : ∀ s (x : Fin B), (inputFormula s).Realize ![x] ↔ inputAt input x.val = s)
    (hn : input.length + 1 < B) :
    (tableauSentence L tm inputFormula).Closed (targetModel B tm input) := by
  refine (closed_iff tm hinput (targetModel B tm input)).mpr
    ⟨fun _ _ _ h => h, fun _ _ _ hs hi hr => ⟨hs, hi, hr⟩, fun _ _ _ _ h => h, fun _ _ _ h => h,
      fun _ _ _ _ _ h => h, fun q t a ht hi => ?_, fun q t t' a htt' hstep => ?_⟩
  · simpa only [rowOf, targetModel, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      targetRow, ht, runFrom, Function.iterate_zero_apply] using (initial_iff tm input q a).mp hi
  · have hb_pos : ∀ i, |(tm.runFrom (tm.initCfg input) t.val).workTapePos i| + 1 < B := fun i => by
      have := tm.abs_workTapePos_runFrom_le input t.val i
      have := t'.isLt
      omega
    have hstep' : rowStep tm input (targetRow tm input t) q a := by cases q <;> exact hstep
    simpa only [rowOf, targetModel, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      targetRow, ← htt', runFrom_succ] using (rowStep_row tm hn hb_pos q a).mp hstep'

private theorem targetRow_le_leastRow (tm : MultiTapeTM m Bool State)
    {inputFormula : Option Bool → (Ordered.language L).Formula (Fin 1)} {input : List Bool}
    (hinput : ∀ s (x : Fin B), (inputFormula s).Realize ![x] ↔ inputAt input x.val = s)
    (hn : input.length + 1 < B) :
    ∀ (n : ℕ) (t : Fin B), t.val = n → ∀ q a,
      targetRow tm input t q a →
        rowOf ((tableauSentence L tm inputFormula).leastModel (Fin B)) t q a := by
  obtain ⟨hread, hsit, helse, hinPrev, hheadPrev, hinit, hstep⟩ :=
    (closed_iff tm hinput _).mp (tableauSentence L tm inputFormula).closed_leastModel
  have hsit' (y : Situation m State) (t a : Fin B)
      (h : situation input (rowOf ((tableauSentence L tm inputFormula).leastModel (Fin B)) t) y a) :
      ![t, a] ∈ (tableauSentence L tm inputFormula).leastModel (Fin B) (.sit y) :=
    hsit y t a h.1 h.2.1 fun i => hread i _ t (h.2.2 i)
  have hlift (t a : Fin B) (q : Tag m State)
      (h : rowStep tm input
        (rowOf ((tableauSentence L tm inputFormula).leastModel (Fin B)) t) q a) :
      stepBodyHolds tm ((tableauSentence L tm inputFormula).leastModel (Fin B)) q t a := by
    cases q with
    | state q' => exact h.imp id fun ⟨y, hy, hs⟩ => ⟨y, hy, hsit' y t a hs⟩
    | out o => exact h.imp id fun ⟨y, o', ho', hs, ho⟩ => ⟨y, o', ho', hsit' y t a hs, ho⟩
    | inPos => exact h.imp id fun ⟨y, hs, hp⟩ => ⟨y, hsit' y t a hs, hinPrev _ t a hp⟩
    | head i sign =>
      exact h.imp id fun ⟨y, hs, hp⟩ => ⟨y, hsit' y t a hs, hheadPrev i sign _ t a hp⟩
    | cell i sign s =>
      exact h.imp (fun ⟨hc, h'⟩ => ⟨hc, h'.imp id (helse i sign t a)⟩)
        fun ⟨y, s', hs', hs, hh, hc⟩ => ⟨y, s', hs', hsit' y t a hs, hh, hc⟩
  intro n
  induction n with
  | zero =>
    intro t ht q a hr
    exact hinit q t a ht <| (initial_iff tm input q a).mpr <| by
      simpa only [targetRow, ht, runFrom, Function.iterate_zero_apply] using hr
  | succ n ih =>
    intro t' ht' q a hr
    let t : Fin B := ⟨n, by have := t'.isLt; omega⟩
    have hb_pos : ∀ i, |(tm.runFrom (tm.initCfg input) n).workTapePos i| + 1 < B := fun i => by
      have := tm.abs_workTapePos_runFrom_le input n i
      have := t'.isLt
      omega
    exact hstep q t t' a ht'.symm <| hlift t a q <|
      rowStep_mono tm input (ih t rfl) q a <|
        (rowStep_row tm hn hb_pos q a).mpr (by simpa only [targetRow, ht', runFrom_succ] using hr)

/-- **Horn tableau acceptance.** The uniform SO∃-Horn sentence `acceptanceHornSentence` holds on
`Fin B` (`2 ≤ B`, `input.length + 1 < B`) iff `tm` halts with output `[true]` by step `B - 1`. -/
theorem realize_acceptanceHornSentence
    (tm : MultiTapeTM m Bool State)
    (inputFormula : Option Bool → (Ordered.language L).Formula (Fin 1))
    (input : List Bool)
    (hinput : ∀ s (a : Fin B), (inputFormula s).Realize ![a] ↔ inputAt input a.val = s)
    (hn : input.length + 1 < B) :
    (acceptanceHornSentence L tm inputFormula).Realize (Fin B) ↔
      (tm.runFrom (tm.initCfg input) (B - 1)).Halted ∧
        (tm.runFrom (tm.initCfg input) (B - 1)).output = [true] := by
  unfold acceptanceHornSentence
  let Φ := tableauSentence L tm inputFormula
  let LM := Φ.leastModel (Fin B)
  let cfgMax := tm.runFrom (tm.initCfg input) (B - 1)
  rw [ESO.Horn.Sentence.realize_iff_leastModel]
  have hcons : Φ.Consistent LM ↔ ∀ C ∈ goalClauses (m := m) (State := State) L, C.Holds LM :=
    ⟨fun h C hC => h C (List.mem_append_right _ hC) (goalClause_head_none hC),
      fun h C hC hnone => (List.mem_append.mp hC).elim
        (fun hdef => absurd (definiteClause_isSome hdef) (by simp [hnone])) (h C)⟩
  have hgoal (q : Tag m State) :
      (⟨1, maxGuard L 0, [tagAtom q 0 0], none⟩ : TClause L m State).Holds LM ↔
        ¬ row cfgMax q (maxFin B) := by
    have hmem : ![maxFin B, maxFin B] ∈ LM (.tag q) ↔ row cfgMax q (maxFin B) :=
      ⟨fun hm => Φ.leastModel_le (closed_targetModel tm hinput hn) (.tag q) hm,
        targetRow_le_leastRow tm hinput hn (maxFin B).val (maxFin B) rfl q (maxFin B)⟩
    fo_simp [ESO.Horn.Clause.Holds, holds_mkAtom, ← Fin.val_inj, List.forall_mem_singleton]
    refine ⟨fun h hr => h ![maxFin B] rfl (hmem.mpr hr), fun h v hv hm => h (hmem.mp ?_)⟩
    rwa [show v 0 = maxFin B from Fin.ext hv] at hm
  rw [hcons]
  simp only [goalClauses, List.forall_mem_append, List.forall_mem_map, hgoal, mem_univList,
    true_implies, mem_rejectViews_iff]
  refine and_congr ?_ ?_
  · rw [Cfg.Halted]
    cases hst : cfgMax.state <;> simp [row, Tag.feature, Feature.Holds, hst]
  · rw [← OutView.ofList_eq_one_iff]
    exact ⟨fun h => Classical.byContradiction fun hne => h _ hne rfl,
      fun heq o hne ho => hne (ho.symm.trans heq)⟩

end Semantics

end Cslib.Complexity.Gradel.Tableau
