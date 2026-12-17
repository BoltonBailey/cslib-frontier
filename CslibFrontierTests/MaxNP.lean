/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

import CslibFrontier.Computability.Complexity.Classes.MaxNP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Logics.FirstOrder.Encoding.PolyTime
import CslibFrontier.Tactic.EncLen

/-! # Checked structural maximization problems and score witnesses -/

set_option linter.privateModule false

namespace CslibFrontierTests.MaxNP

open Cslib.Complexity Cslib.Logic FirstOrder Language Turing.MultiTapeTM

/-! ### Empty-relation boundary witness -/

/-- The only feasible solution is the empty list of relation tables, of value one. -/
private def constantProblem {L : Language} (v : Vocabulary L) :
    MaxNPFormula.OptimizationProblem v where
  solutionDecoder := PartialDecoder.ofDecoder (Decoder.list Decoder.bits)
  Feasible _ tables := tables = []
  exists_feasible _ := ⟨[], rfl⟩
  feasible_mem_P := mem_P.mpr ⟨fun p => p.2.isEmpty,
    (ComputableInPolyTime.listIsEmpty (encA := encBits)).comp (ComputableInPolyTime.snd _ _),
    fun _ => List.isEmpty_iff.symm⟩
  solution_length_bound := ⟨Polynomial.C ((encList encBits) []).length, by
    intro a b h
    subst b
    simp⟩
  value _ := 1
  computableInPolyTime_value := ComputableInPolyTime.const 1
  goal := .maximize

private def trueMatrix (L : Language) : MaxNPFormula L where
  relationCount := 0
  arity := Fin.elim0
  counted := 0
  witnesses := 0
  matrix := ⊤
  matrix_isQF := BoundedFormula.IsQF.top

private theorem constant_mem_MaxSNP0 {L : Language} [L.IsRelational] (v : Vocabulary L) :
    MaxSNP0 (constantProblem v) := by
  refine ⟨trueMatrix L, rfl, rfl, ?_, ?_⟩
  · intro a tables
    change tables = [] ↔ (trueMatrix L).solutionVocabulary.WellFormed ⟨a.val.card, tables⟩
    simp [Vocabulary.WellFormed, trueMatrix, ESO.varLanguage.vocabulary]
  · intro a tables _
    change 1 = (trueMatrix L).score v a.val tables
    let _ := v.decode a.val
    let _ := (trueMatrix L).solutionVocabulary.decode ⟨a.val.card, tables⟩
    rw [MaxNPFormula.score]
    symm
    apply Nat.card_eq_one_iff_unique.mpr
    refine ⟨⟨fun x y => Subtype.ext (funext fun i => i.elim0)⟩, ?_⟩
    refine ⟨⟨Fin.elim0, Fin.elim0, ?_⟩⟩
    exact Formula.realize_top.mpr trivial

example {L : Language} [L.IsRelational] (v : Vocabulary L) :
    MaxNP (constantProblem v) ∧ MaxSNP (constantProblem v) :=
  ⟨(constant_mem_MaxSNP0 v).maxNP, (constant_mem_MaxSNP0 v).maxSNP⟩

/-! ### Nonempty counted block and selected unary relation in `MaxSNP0` -/

private inductive UnaryRel : ℕ → Type
  | p : UnaryRel 1

private abbrev unaryLang : Language.{0, 0} where
  Functions _ := Empty
  Relations := UnaryRel

private instance : unaryLang.IsRelational :=
  fun _ => inferInstanceAs (IsEmpty Empty)

private abbrev unaryVocab : Vocabulary unaryLang where
  count := 1
  symbol :=
    { toFun := fun _ => ⟨1, .p⟩
      invFun := fun _ => 0
      left_inv := fun i => (Fin.eq_zero i).symm
      right_inv := fun r => match r with | ⟨_, .p⟩ => rfl }

/-- Count elements satisfying both the input unary relation `P` and the selected unary
relation `S`: `P(x₀) ∧ S(x₀)`. -/
private abbrev intersectUnaryFormula : MaxNPFormula unaryLang where
  relationCount := 1
  arity := fun _ => 1
  counted := 1
  witnesses := 0
  matrix :=
    Relations.formula
      (Sum.inl .p : (unaryLang.sum (ESO.varLanguage fun _ : Fin 1 => 1)).Relations 1)
      (fun _ => Term.var (.inl 0)) ⊓
    Relations.formula
      (Sum.inr ⟨0, rfl⟩ : (unaryLang.sum (ESO.varLanguage fun _ : Fin 1 => 1)).Relations 1)
      (fun _ => Term.var (.inl 0))
  matrix_isQF := BoundedFormula.IsQF.inf
    (BoundedFormula.IsQF.of_isAtomic (BoundedFormula.IsAtomic.rel _ _))
    (BoundedFormula.IsQF.of_isAtomic (BoundedFormula.IsAtomic.rel _ _))

private theorem list_count_true_eq_card (l : List Bool) (n : ℕ) (hl : l.length = n) :
    l.count true = Nat.card {i : Fin n // l.getD i false = true} := by
  subst hl
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  induction l with
  | nil => simp
  | cons b bs ih =>
    simp only [List.count_cons, List.length_cons, Fin.sum_univ_succ, Fin.val_zero,
      List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ, ← ih]
    cases b <;> simp [Nat.add_comm]

private theorem unarySol_wellFormed_iff (n : ℕ) (tables : List (List Bool)) :
    (ESO.varLanguage.vocabulary (fun _ : Fin 1 => 1) (Equiv.refl (Fin 1))).WellFormed
      ⟨n, tables⟩ ↔ tables.length = 1 ∧ (tables.getD 0 []).length = n := by
  constructor
  · rintro ⟨hlen, htab⟩
    refine ⟨hlen, ?_⟩
    have h0 : (tables.getD 0 []).length = n ^ 1 := htab ⟨0, Nat.zero_lt_one⟩
    simpa using h0
  · rintro ⟨hlen, htab⟩
    refine ⟨hlen, fun i => ?_⟩
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.eq_zero i
    subst hi
    change (tables.getD 0 []).length = n ^ 1
    simpa using htab

private theorem score_intersectUnary (a : {a : EncodedStructure // unaryVocab.WellFormed a})
    (tables : List (List Bool))
    (ht : intersectUnaryFormula.solutionVocabulary.WellFormed ⟨a.val.card, tables⟩) :
    intersectUnaryFormula.score unaryVocab a.val tables =
      ((a.val.tables.getD 0 []).zipWith (· && ·) (tables.getD 0 [])).count true := by
  have hp : (a.val.tables.getD 0 []).length = a.val.card := by
    simpa [Vocabulary.arity] using a.property.2 0
  have hs : (tables.getD 0 []).length = a.val.card :=
    ((unarySol_wellFormed_iff a.val.card tables).mp ht).2
  have hlen :
      ((a.val.tables.getD 0 []).zipWith (· && ·) (tables.getD 0 [])).length = a.val.card := by
    simp only [List.length_zipWith, hp, hs, min_self]
  rw [list_count_true_eq_card _ a.val.card hlen, MaxNPFormula.score]
  let _ := unaryVocab.decode a.val
  let _ := intersectUnaryFormula.solutionVocabulary.decode ⟨a.val.card, tables⟩
  have hrel (x : Fin 1 → Fin a.val.card) :
      (∃ y : Fin 0 → Fin a.val.card, intersectUnaryFormula.matrix.Realize (Sum.elim x y)) ↔
        ((a.val.tables.getD 0 []).zipWith (· && ·) (tables.getD 0 [])).getD (x 0) false = true := by
    have hidx : tupleIndex (fun _ : Fin 1 => x 0) = (x 0 : ℕ) := by
      simp [tupleIndex_apply]
    have hzip : ((a.val.tables.getD 0 []).zipWith (· && ·) (tables.getD 0 [])).getD (x 0) false =
        ((a.val.tables.getD 0 []).getD (x 0) false && (tables.getD 0 []).getD (x 0) false) := by
      have hi1 : (x 0 : ℕ) < (a.val.tables.getD 0 []).length := by omega
      have hi2 : (x 0 : ℕ) < (tables.getD 0 []).length := by omega
      have hi3 : (x 0 : ℕ) <
          ((a.val.tables.getD 0 []).zipWith (· && ·) (tables.getD 0 [])).length := by omega
      rw [List.getD_eq_getElem _ _ hi3, List.getD_eq_getElem _ _ hi1,
        List.getD_eq_getElem _ _ hi2, List.getElem_zipWith]
    have hmat (y : Fin 0 → Fin a.val.card) :
        intersectUnaryFormula.matrix.Realize (Sum.elim x y) ↔
          ((a.val.tables.getD 0 []).getD (x 0) false = true ∧
            (tables.getD 0 []).getD (x 0) false = true) := by
      rw [Formula.Realize, BoundedFormula.realize_inf]
      change ((a.val.tables.getD 0 []).getD (tupleIndex fun _ : Fin 1 => x 0) false = true ∧
          (tables.getD 0 []).getD (tupleIndex fun _ : Fin 1 => x 0) false = true) ↔ _
      rw [hidx]
    rw [hzip, Bool.and_eq_true]
    exact ⟨fun ⟨y, hy⟩ => (hmat y).mp hy, fun h => ⟨Fin.elim0, (hmat Fin.elim0).mpr h⟩⟩
  refine Nat.card_congr
    { toFun := fun x => ⟨x.val 0, (hrel x.val).mp x.property⟩
      invFun := fun i => ⟨fun _ => i.val, (hrel (fun _ => i.val)).mpr i.property⟩
      left_inv := fun x => Subtype.ext (funext fun j => by rw [Fin.eq_zero j])
      right_inv := fun _ => rfl }

/-- Native NPO problem counting elements common to an input unary relation and a selected
unary relation table. -/
private def intersectUnaryProblem : MaxNPFormula.OptimizationProblem unaryVocab where
  solutionDecoder := PartialDecoder.ofDecoder (Decoder.list Decoder.bits)
  Feasible a tables := intersectUnaryFormula.solutionVocabulary.WellFormed ⟨a.val.card, tables⟩
  exists_feasible a := ⟨[List.replicate a.val.card false],
    (unarySol_wellFormed_iff a.val.card _).mpr ⟨rfl, by simp⟩⟩
  feasible_mem_P := by
    refine mem_P.mpr ⟨fun p =>
        intersectUnaryFormula.solutionVocabulary.checkShape ⟨p.1.val.card, p.2⟩,
      ?_, fun p => (Vocabulary.checkShape_eq_true_iff _ _).symm⟩
    have hval : ComputableInPolyTime
        (fun a : {a : EncodedStructure // unaryVocab.WellFormed a} => a.val)
        (MaxNPFormula.encInput unaryVocab) encStructure :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have hfst : ComputableInPolyTime
        (fun p : {a : EncodedStructure // unaryVocab.WellFormed a} × List (List Bool) =>
          p.1.val.card)
        (encProd (MaxNPFormula.encInput unaryVocab) (encList encBits)) encUnary :=
      encStructure_card_polyTime (hval.comp (ComputableInPolyTime.fst _ _))
    exact Vocabulary.computableInPolyTime_checkShape.comp
      (encStructure_mk_polyTime hfst (ComputableInPolyTime.snd _ _))
  solution_length_bound := by
    refine ⟨Polynomial.C 2 * Polynomial.X + Polynomial.C 4, fun a tables h => ?_⟩
    obtain ⟨hlen, htab⟩ := (unarySol_wellFormed_iff a.val.card tables).mp h
    cases tables with
    | nil => cases hlen
    | cons t ts =>
      cases ts with
      | cons _ _ => cases hlen
      | nil =>
        have ht : t.length = a.val.card := by simpa using htab
        have ha : a.val.card ≤ (MaxNPFormula.encInput unaryVocab a).length :=
          card_le_length_encStructure a.val
        have hts : (encList encBits [t]).length ≤ 2 * t.length + 4 := by
          enc_len
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        omega
  value p := ((p.1.val.tables.getD 0 []).zipWith (· && ·) (p.2.getD 0 [])).count true
  computableInPolyTime_value := by
    have hval : ComputableInPolyTime
        (fun a : {a : EncodedStructure // unaryVocab.WellFormed a} => a.val)
        (MaxNPFormula.encInput unaryVocab) encStructure :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have hin : ComputableInPolyTime
        (fun p : {a : EncodedStructure // unaryVocab.WellFormed a} × List (List Bool) =>
          p.1.val.tables.getD 0 [])
        (encProd (MaxNPFormula.encInput unaryVocab) (encList encBits)) encBits :=
      ComputableInPolyTime.listGetDWithInput
        (encStructure_tables_polyTime (hval.comp (ComputableInPolyTime.fst _ _)))
        (ComputableInPolyTime.const 0) []
    have hsol : ComputableInPolyTime
        (fun p : {a : EncodedStructure // unaryVocab.WellFormed a} × List (List Bool) =>
          p.2.getD 0 [])
        (encProd (MaxNPFormula.encInput unaryVocab) (encList encBits)) encBits :=
      ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.snd _ _)
        (ComputableInPolyTime.const 0) []
    have hzip : ComputableInPolyTime
        (fun p : {a : EncodedStructure // unaryVocab.WellFormed a} × List (List Bool) =>
          (p.1.val.tables.getD 0 []).zipWith (· && ·) (p.2.getD 0 []))
        (encProd (MaxNPFormula.encInput unaryVocab) (encList encBits)) encBits :=
      (ComputableInPolyTime.bitsZipWith (· && ·)).comp (hin.prod hsol)
    have hcnt := ComputableInPolyTime.bitsCountWithInput hzip (ComputableInPolyTime.const true)
    exact ComputableInPolyTime.unary_to_binary.comp hcnt
  goal := .maximize

private theorem intersectUnary_mem_MaxSNP0 : MaxSNP0 intersectUnaryProblem :=
  ⟨intersectUnaryFormula, rfl, rfl, fun _ _ => Iff.rfl, fun a tables h =>
    (score_intersectUnary a tables h).symm⟩

example : MaxNP intersectUnaryProblem ∧ MaxSNP intersectUnaryProblem :=
  ⟨intersectUnary_mem_MaxSNP0.maxNP,
    MaxSNP.of_lReduction (LReduction.refl _) intersectUnary_mem_MaxSNP0.maxSNP⟩

/-- A 3-element input structure with `P = {0, 2}`. -/
private abbrev sampleUnary : EncodedStructure := ⟨3, [ [true, false, true] ]⟩

private theorem sampleUnary_wellFormed : unaryVocab.WellFormed sampleUnary := by
  refine ⟨rfl, fun i => ?_⟩
  rw [Fin.eq_zero i]
  rfl

private abbrev sampleUnaryTableOne : List (List Bool) := [ [true, true, false] ]
private abbrev sampleUnaryTableTwo : List (List Bool) := [ [true, false, true] ]

example :
    intersectUnaryFormula.solutionVocabulary.WellFormed ⟨sampleUnary.card, sampleUnaryTableOne⟩ ∧
    intersectUnaryFormula.solutionVocabulary.WellFormed ⟨sampleUnary.card, sampleUnaryTableTwo⟩ ∧
    intersectUnaryFormula.score unaryVocab sampleUnary sampleUnaryTableOne = 1 ∧
    intersectUnaryFormula.score unaryVocab sampleUnary sampleUnaryTableTwo = 2 ∧
    intersectUnaryFormula.score unaryVocab sampleUnary sampleUnaryTableTwo ≤
      sampleUnary.card ^ 1 := by
  have h1 : intersectUnaryFormula.solutionVocabulary.WellFormed
      ⟨sampleUnary.card, sampleUnaryTableOne⟩ :=
    (unarySol_wellFormed_iff _ _).mpr ⟨rfl, rfl⟩
  have h2 : intersectUnaryFormula.solutionVocabulary.WellFormed
      ⟨sampleUnary.card, sampleUnaryTableTwo⟩ :=
    (unarySol_wellFormed_iff _ _).mpr ⟨rfl, rfl⟩
  have hs1 : intersectUnaryFormula.score unaryVocab sampleUnary sampleUnaryTableOne = 1 := by
    rw [score_intersectUnary ⟨sampleUnary, sampleUnary_wellFormed⟩ sampleUnaryTableOne h1]
    decide
  have hs2 : intersectUnaryFormula.score unaryVocab sampleUnary sampleUnaryTableTwo = 2 := by
    rw [score_intersectUnary ⟨sampleUnary, sampleUnary_wellFormed⟩ sampleUnaryTableTwo h2]
    decide
  exact ⟨h1, h2, hs1, hs2,
    intersectUnaryFormula.score_le_pow unaryVocab sampleUnary sampleUnaryTableTwo⟩

/-! ### Nonempty existential-witness score witness (`witnesses = 1`) -/

private inductive DigraphRel : ℕ → Type
  | edge : DigraphRel 2

private abbrev digraphLang : Language.{0, 0} where
  Functions _ := Empty
  Relations := DigraphRel

private instance : digraphLang.IsRelational :=
  fun _ => inferInstanceAs (IsEmpty Empty)

private abbrev digraphVocab : Vocabulary digraphLang where
  count := 1
  symbol :=
    { toFun := fun _ => ⟨2, .edge⟩
      invFun := fun _ => 0
      left_inv := fun i => (Fin.eq_zero i).symm
      right_inv := fun r => match r with | ⟨_, .edge⟩ => rfl }

/-- Count vertices `x` having at least one out-neighbor `y` in the selected unary relation `S`:
`∃ y, E(x, y) ∧ S(y)`. -/
private abbrev hasEdgeToSelectedFormula : MaxNPFormula digraphLang where
  relationCount := 1
  arity := fun _ => 1
  counted := 1
  witnesses := 1
  matrix :=
    Relations.formula
      (Sum.inl .edge : (digraphLang.sum (ESO.varLanguage fun _ : Fin 1 => 1)).Relations 2)
      (![Term.var (.inl 0), Term.var (.inr 0)]) ⊓
    Relations.formula
      (Sum.inr ⟨0, rfl⟩ : (digraphLang.sum (ESO.varLanguage fun _ : Fin 1 => 1)).Relations 1)
      (fun _ => Term.var (.inr 0))
  matrix_isQF := BoundedFormula.IsQF.inf
    (BoundedFormula.IsQF.of_isAtomic (BoundedFormula.IsAtomic.rel _ _))
    (BoundedFormula.IsQF.of_isAtomic (BoundedFormula.IsAtomic.rel _ _))

/-- A 3-vertex directed graph with edges `0 → 1` (index 3), `0 → 2` (index 6), and
`1 → 2` (index 7) under `tupleIndex`. -/
private abbrev sampleDigraph : EncodedStructure :=
  ⟨3, [ [false, false, false, true, false, false, true, true, false] ]⟩

private abbrev targetSetOne : List (List Bool) := [ [false, true, false] ]
private abbrev targetSetTwo : List (List Bool) := [ [false, true, true] ]

private theorem score_hasEdgeToSelected (tables : List (List Bool)) :
    hasEdgeToSelectedFormula.score digraphVocab sampleDigraph tables =
      (Finset.univ.filter fun x : Fin 3 =>
        ∃ y : Fin 3,
          (sampleDigraph.tables.getD 0 []).getD ((x : ℕ) + (y : ℕ) * 3) false = true ∧
          (tables.getD 0 []).getD (y : ℕ) false = true).card := by
  rw [MaxNPFormula.score]
  let _ := digraphVocab.decode sampleDigraph
  let _ := hasEdgeToSelectedFormula.solutionVocabulary.decode ⟨sampleDigraph.card, tables⟩
  have hiff (x : Fin 1 → Fin 3) :
      (∃ y : Fin 1 → Fin 3, hasEdgeToSelectedFormula.matrix.Realize (Sum.elim x y)) ↔
        ∃ y : Fin 3,
          (sampleDigraph.tables.getD 0 []).getD ((x 0 : ℕ) + (y : ℕ) * 3) false = true ∧
          (tables.getD 0 []).getD (y : ℕ) false = true := by
    have htuple (u v : Fin 3) : tupleIndex ![u, v] = (u : ℕ) + (v : ℕ) * 3 := by
      simp [tupleIndex_apply, Fin.sum_univ_two]
    have hmat (y : Fin 1 → Fin 3) :
        hasEdgeToSelectedFormula.matrix.Realize (Sum.elim x y) ↔
          (sampleDigraph.tables.getD 0 []).getD ((x 0 : ℕ) + (y 0 : ℕ) * 3) false = true ∧
          (tables.getD 0 []).getD (y 0 : ℕ) false = true := by
      rw [Formula.Realize, BoundedFormula.realize_inf]
      have harg1 : tupleIndex (fun _ : Fin 1 => y 0) = (y 0 : ℕ) := by
        simp [tupleIndex_apply]
      change ((sampleDigraph.tables.getD 0 []).getD (tupleIndex _) false = true ∧
        (tables.getD 0 []).getD (tupleIndex fun _ : Fin 1 => y 0) false = true) ↔ _
      rw [harg1, ← htuple (x 0) (y 0)]
      exact and_congr_left fun _ =>
        iff_of_eq (congrArg
          (fun f => (sampleDigraph.tables.getD 0 []).getD (tupleIndex f) false = true)
          (funext fun i => by fin_cases i <;> rfl))
    exact ⟨fun ⟨y, hy⟩ => ⟨y 0, (hmat y).mp hy⟩,
      fun ⟨y, hy⟩ => ⟨fun _ => y, (hmat (fun _ => y)).mpr hy⟩⟩
  have hcongr :
      Nat.card {x : Fin 1 → Fin 3 //
        ∃ y : Fin 1 → Fin 3, hasEdgeToSelectedFormula.matrix.Realize (Sum.elim x y)} =
      Nat.card {x : Fin 3 //
        ∃ y : Fin 3,
          (sampleDigraph.tables.getD 0 []).getD ((x : ℕ) + (y : ℕ) * 3) false = true ∧
          (tables.getD 0 []).getD (y : ℕ) false = true} :=
    Nat.card_congr
      { toFun := fun x => ⟨x.val 0, (hiff x.val).mp x.property⟩
        invFun := fun v => ⟨fun _ => v.val, (hiff (fun _ => v.val)).mpr v.property⟩
        left_inv := fun x => Subtype.ext (funext fun i => by rw [Fin.eq_zero i])
        right_inv := fun _ => rfl }
  rw [hcongr, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- On the same well-formed digraph, `S = {1}` yields score 1 (only vertex 0 reaches `{1}`)
while `S = {1, 2}` yields score 2 (vertex 0 has two witnesses `1, 2` and is counted once,
vertex 1 has witness `2`, and vertex 2 has none). -/
example :
    digraphVocab.WellFormed sampleDigraph ∧
    hasEdgeToSelectedFormula.solutionVocabulary.WellFormed ⟨sampleDigraph.card, targetSetOne⟩ ∧
    hasEdgeToSelectedFormula.solutionVocabulary.WellFormed ⟨sampleDigraph.card, targetSetTwo⟩ ∧
    hasEdgeToSelectedFormula.score digraphVocab sampleDigraph targetSetOne = 1 ∧
    hasEdgeToSelectedFormula.score digraphVocab sampleDigraph targetSetTwo = 2 := by
  refine ⟨?_, (unarySol_wellFormed_iff _ _).mpr ⟨rfl, rfl⟩,
    (unarySol_wellFormed_iff _ _).mpr ⟨rfl, rfl⟩, ?_, ?_⟩
  · refine ⟨rfl, fun i => ?_⟩
    rw [Fin.eq_zero i]
    rfl
  · rw [score_hasEdgeToSelected]; decide
  · rw [score_hasEdgeToSelected]; decide

end CslibFrontierTests.MaxNP
