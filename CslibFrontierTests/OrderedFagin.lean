/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.Ordered.Reachability
import CslibFrontier.Computability.Complexity.Classes.LogSpace.FirstOrder.TransitiveClosure
import CslibFrontier.Computability.Complexity.Fagin.Ordered
import CslibFrontier.Computability.Complexity.Fagin.Ordered.Verifier
import CslibFrontier.Foundations.Relation.Transport
import Mathlib.ModelTheory.Graph
import Mathlib.Tactic.FinCases

/-! # Ordered Fagin ESO verifier and reachability (`NL`-completeness) tests -/

set_option linter.privateModule false

namespace CslibFrontierTests.OrderedFagin

open FirstOrder Language Structure Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered
open Cslib.Complexity Turing.MultiTapeTM
open Cslib.ForMathlib.Relation (reflTransGen_equiv_iff)

/-- `encStructure` preserves the exact bitstring of the former tuple encoding
`encProd encUnary (encList encBits)`. -/
example (a : EncodedStructure) :
    encStructure a = encProd encUnary (encList encBits) (a.card, a.tables) :=
  rfl

private def mkOrderedGraph (n : ℕ) (hn : 2 ≤ n) (edge : Fin n → Fin n → Bool) :
    Ordered.Structure Language.graph where
  size := n
  size_ge_two := hn
  input :=
    { funMap := fun f => isEmptyElim f
      RelMap | .adj, x => edge (x 0) (x 1) = true }

private def oneEdge (forward : Bool) : Ordered.Structure Language.graph :=
  mkOrderedGraph 2 le_rfl fun x y => if forward then x == 0 && y == 1 else x == 1 && y == 0

private def graphVocabulary : Vocabulary Language.graph where
  count := 1
  symbol :=
    { toFun := fun _ => ⟨2, adj⟩
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun ⟨_, .adj⟩ => rfl }

/-! ### Order-sensitive ESO queries and strict verifier witness layout -/

private def edgeZeroMax : (language Language.graph).Sentence :=
  Relations.boundedFormula (L := language Language.graph) (Sum.inl adj)
    ![zero Language.graph, max Language.graph]

private def edgeZeroMaxQuery : Query Language.graph := {M | edgeZeroMax.Realize M}

/-- Swapping vertices yields an unordered isomorphism that flips the ordered query `edgeZeroMax`. -/
example :
    Nonempty (oneEdge true ≃[Language.graph] oneEdge false) ∧
    encode graphVocabulary (oneEdge true) ∈ edgeZeroMaxQuery.encodedLanguage graphVocabulary ∧
    encode graphVocabulary (oneEdge false) ∉ edgeZeroMaxQuery.encodedLanguage graphVocabulary := by
  refine ⟨⟨{
    toEquiv := Equiv.swap (0 : Fin 2) (1 : Fin 2)
    map_fun' := fun f => isEmptyElim f
    map_rel' := by
      intro _ r xs; cases r
      change ((Equiv.swap (0 : Fin 2) 1 (xs 0) == 1 &&
        Equiv.swap (0 : Fin 2) 1 (xs 1) == 0) : Bool) = true ↔
        ((xs 0 == (0 : Fin 2) && xs 1 == (1 : Fin 2)) : Bool) = true
      generalize xs 0 = a; generalize xs 1 = b
      fin_cases a <;> fin_cases b <;> decide }⟩,
    (mem_encodedLanguage_encode _ _ _).mpr
      (by change (((0 : Fin 2) == 0 && (1 : Fin 2) == 1) : Bool) = true; decide),
    by
      rw [mem_encodedLanguage_encode]
      change ¬(((0 : Fin 2) == 1 && (1 : Fin 2) == 0) : Bool) = true
      decide⟩

private abbrev witnessLanguage (L : Language) :=
  (language L).sum (ESO.varLanguage fun _ : Fin 1 => 1)

private def marked {L : Language} {k : ℕ} (t : (witnessLanguage L).Term (Empty ⊕ Fin k)) :
    (witnessLanguage L).BoundedFormula Empty k :=
  Relations.boundedFormula₁ (Sum.inr ⟨0, rfl⟩) t

private def numeric {L : Language} {k : ℕ} (c : NumericFunction 0) :
    (witnessLanguage L).Term (Empty ⊕ Fin k) :=
  .func (Sum.inl (Sum.inr c)) Fin.elim0

private abbrev coloring : ESO.Sentence (language Language.graph) where
  Var := Fin 1
  arity _ := 1
  matrix := marked (numeric .zero) ⊓
    ((marked (numeric .max)).not ⊓
      ((Relations.boundedFormula₂ (Sum.inl (Sum.inl adj)) (.var (.inr 0)) (.var (.inr 1))).imp
        ((marked (.var (.inr 0))).iff ((marked (.var (.inr 1))).not))).all.all)

private def coloringQuery : Query Language.graph := {M | coloring.Realize M}

private def loop : Ordered.Structure Language.graph :=
  mkOrderedGraph 2 le_rfl fun x y => x == 0 && y == 0

private def colorLayout : coloring.Layout where
  blocks := 1
  block := (Equiv.refl _).toEmbedding
  degree := 1
  arity_le _ := le_rfl

private def colorInput : EncodedStructure := ⟨2, [ [false, false, true, false] ]⟩
private def colorCertificate : List Bool := true :: List.replicate 13 false

/-- Existential coloring accepts `oneEdge true` and rejects `loop`. -/
example :
    encode graphVocabulary (oneEdge true) ∈ coloringQuery.encodedLanguage graphVocabulary ∧
    encode graphVocabulary loop ∉ coloringQuery.encodedLanguage graphVocabulary := by
  refine ⟨?_, ?_⟩
  · rw [mem_encodedLanguage_encode]
    let _ : Fact (2 ≤ 2) := ⟨by decide⟩
    let _ : Language.graph.Structure (Fin 2) := (oneEdge true).input
    let R : Fin 1 → Set (Fin 1 → Fin 2) := fun _ => {xs | xs 0 = 0}
    refine ⟨R, ?_⟩
    let _ := ESO.varLanguage.structure (arity := fun _ : Fin 1 => 1) R
    change Fin 2 ⊨ coloring.matrix
    simp only [coloring, Sentence.Realize, Formula.Realize, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_iff]
    change (0 : Fin 2) = 0 ∧ (¬(1 : Fin 2) = 0) ∧
      ∀ x y : Fin 2, ((x == 0 && y == 1) : Bool) = true → (x = 0 ↔ ¬y = 0)
    refine ⟨rfl, by decide, fun x y h => ?_⟩
    fin_cases x <;> fin_cases y <;> revert h <;> decide
  · rw [mem_encodedLanguage_encode]
    rintro ⟨R, hR⟩
    change Fin 1 → Set (Fin 1 → Fin 2) at R
    let _ : Fact (2 ≤ 2) := ⟨by decide⟩
    let _ : Language.graph.Structure (Fin 2) := loop.input
    let _ := ESO.varLanguage.structure (arity := fun _ : Fin 1 => 1) R
    change Fin 2 ⊨ coloring.matrix at hR
    simp only [coloring, Sentence.Realize, Formula.Realize, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_iff] at hR
    have hz := hR.1
    have he := hR.2.2 (0 : Fin 2) (0 : Fin 2)
    simp only [marked] at hz he
    erw [BoundedFormula.realize_rel₁] at hz
    erw [BoundedFormula.realize_rel₂, BoundedFormula.realize_rel₁,
      BoundedFormula.realize_rel₁] at he
    change ![(0 : Fin 2)] ∈ R 0 at hz
    change (((0 : Fin 2) == 0 && (0 : Fin 2) == 0) : Bool) = true →
      (![(0 : Fin 2)] ∈ R 0 ↔ ¬![(0 : Fin 2)] ∈ R 0) at he
    exact ((he (by decide)).mp hz) hz

/-- Existential coloring validates its framed witness layout and rejects truncated or padded
certificates in `strictVerifier`. -/
example :
    (∃ w : List Bool,
      w.length = colorLayout.polynomial.eval (encStructure colorInput).length ∧
      colorLayout.witnessInput (Equiv.refl _) (colorInput, w) ∈
        queryLanguage (graphVocabulary.sum
          (ESO.varLanguage.vocabulary coloring.arity (Equiv.refl _))) coloring.orderedMatrix) ∧
    strictVerifier encStructure colorLayout.polynomial (fun _ => true)
      (colorInput, colorCertificate) = true ∧
    strictVerifier encStructure colorLayout.polynomial (fun _ => true)
      (colorInput, colorCertificate.drop 1) ≠ true ∧
    strictVerifier encStructure colorLayout.polynomial (fun _ => true)
      (colorInput, colorCertificate ++ [false]) ≠ true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨colorCertificate, ?_, ?_⟩
    · rw [ESO.Sentence.Layout.eval_polynomial]
      decide +kernel
    · apply (colorLayout.mem_queryLanguage_witnessInput (Equiv.refl _) graphVocabulary _ _).mpr
      refine ⟨by decide, by decide, ?_⟩
      let _ : Fact (2 ≤ 2) := ⟨by decide⟩
      let _ : Language.graph.Structure (Fin 2) := graphVocabulary.decode colorInput
      let _ := ESO.varLanguage.structure (arity := fun _ : Fin 1 => 1)
        (colorLayout.certRel 2 (encStructure colorInput).length colorCertificate)
      change Fin 2 ⊨ coloring.matrix
      simp only [coloring, Sentence.Realize, Formula.Realize, BoundedFormula.realize_inf,
        BoundedFormula.realize_not, BoundedFormula.realize_all, BoundedFormula.realize_imp,
        BoundedFormula.realize_iff]
      refine ⟨rfl, by
          change ¬false = true
          decide, fun x y => ?_⟩
      fin_cases x <;> fin_cases y <;>
        change (_ = true → (_ = true ↔ ¬_ = true)) <;> decide +kernel
  · rw [strictVerifier_eq_true_iff, ESO.Sentence.Layout.eval_polynomial]
    decide +kernel
  · intro h
    have hlen := length_eq_of_strictVerifier_eq_true h
    rw [ESO.Sentence.Layout.eval_polynomial] at hlen
    change 13 = 14 at hlen
    omega
  · intro h
    have hlen := length_eq_of_strictVerifier_eq_true h
    rw [ESO.Sentence.Layout.eval_polynomial] at hlen
    change 15 = 14 at hlen
    omega

private def emptyVocabulary : Vocabulary Language.empty where
  count := 0
  symbol := Equiv.equivOfIsEmpty _ _

private def emptyInput (n : ℕ) (hn : 2 ≤ n) : Ordered.Structure Language.empty where
  size := n
  size_ge_two := hn
  input.funMap f := isEmptyElim f
  input.RelMap r := isEmptyElim r

private abbrev bitWitness : ESO.Sentence (language Language.empty) where
  Var := Fin 1
  arity _ := 1
  matrix := ((marked (.var (.inr 0))).iff
    (Relations.boundedFormula₂ (Sum.inl (Sum.inr NumericRelation.bit))
      (.var (.inr 0)) (numeric .one))).all ⊓ marked (numeric .max)

private def bitQuery : Query Language.empty := {M | bitWitness.Realize M}

private def always : Query Language.graph :=
  {M | (ESO.Sentence.ofSentence (⊤ : (language Language.graph).Sentence)).Realize M}

/-- Canonical BIT witness separates `Fin 3` from `Fin 2`, and malformed/small inputs are rejected
even for the tautological query `always`. -/
example :
    encode emptyVocabulary (emptyInput 3 (by decide)) ∈
      bitQuery.encodedLanguage emptyVocabulary ∧
    encode emptyVocabulary (emptyInput 2 (by decide)) ∉
      bitQuery.encodedLanguage emptyVocabulary ∧
    ⟨2, []⟩ ∉ always.encodedLanguage graphVocabulary ∧
    ⟨2, [ [false, false, false, false], [] ]⟩ ∉ always.encodedLanguage graphVocabulary ∧
    ⟨2, [ [false] ]⟩ ∉ always.encodedLanguage graphVocabulary ∧
    ⟨0, [ [] ]⟩ ∉ always.encodedLanguage graphVocabulary ∧
    ⟨1, [ [false] ]⟩ ∉ always.encodedLanguage graphVocabulary := by
  refine ⟨?_, ?_,
    Query.not_mem_encodedLanguage_of_not_wellFormed _ _ (by decide),
    Query.not_mem_encodedLanguage_of_not_wellFormed _ _ (by decide),
    Query.not_mem_encodedLanguage_of_not_wellFormed _ _ (by decide),
    Query.not_mem_encodedLanguage_of_lt_two _ _ (by decide),
    Query.not_mem_encodedLanguage_of_lt_two _ _ (by decide)⟩
  · rw [mem_encodedLanguage_encode]
    let _ : Fact (2 ≤ 3) := ⟨by decide⟩
    let _ : Language.empty.Structure (Fin 3) := (emptyInput 3 (by decide)).input
    let R : Fin 1 → Set (Fin 1 → Fin 3) := fun _ => {xs | (xs 0).val.testBit 1 = true}
    refine ⟨R, ?_⟩
    let _ := ESO.varLanguage.structure (arity := fun _ : Fin 1 => 1) R
    change Fin 3 ⊨ bitWitness.matrix
    simp only [bitWitness, Sentence.Realize, Formula.Realize, BoundedFormula.realize_inf,
      BoundedFormula.realize_all, BoundedFormula.realize_iff]
    change (∀ x : Fin 3, (x.val.testBit 1 = true ↔ x.val.testBit 1 = true)) ∧
      (2 : ℕ).testBit 1 = true
    exact ⟨fun _ => Iff.rfl, by decide⟩
  · rw [mem_encodedLanguage_encode]
    rintro ⟨R, hR⟩
    change Fin 1 → Set (Fin 1 → Fin 2) at R
    let _ : Fact (2 ≤ 2) := ⟨by decide⟩
    let _ : Language.empty.Structure (Fin 2) := (emptyInput 2 (by decide)).input
    let _ := ESO.varLanguage.structure (arity := fun _ : Fin 1 => 1) R
    change Fin 2 ⊨ bitWitness.matrix at hR
    simp only [bitWitness, Sentence.Realize, Formula.Realize, BoundedFormula.realize_inf,
      BoundedFormula.realize_all, BoundedFormula.realize_iff] at hR
    have hmax := hR.2
    have hbit := hR.1 (1 : Fin 2)
    simp only [marked] at hmax hbit
    erw [BoundedFormula.realize_rel₁] at hmax
    erw [BoundedFormula.realize_rel₁, BoundedFormula.realize_rel₂] at hbit
    change ![(1 : Fin 2)] ∈ R 0 at hmax
    change ![(1 : Fin 2)] ∈ R 0 ↔ (1 : ℕ).testBit 1 = true at hbit
    exact (by decide : ¬(1 : ℕ).testBit 1 = true) (hbit.mp hmax)

/-! ### Ordered `Reach`, `STReach`, `STCON` bridges, and `FO`-completeness -/

private def twoReverseLoopsGraph : Ordered.Structure Language.graph :=
  mkOrderedGraph 2 (by decide) fun x y => (x == 1 && y == 0) || x == y

private def fourZigzagGraph : Ordered.Structure Language.graph :=
  mkOrderedGraph 4 (by decide) fun x y =>
    (x == 0 && y == 2) || (x == 2 && y == 1) || (x == 1 && y == 3)

private def fourCycleIsolatedMaxGraph : Ordered.Structure Language.graph :=
  mkOrderedGraph 4 (by decide) fun x y =>
    (x == 0 && y == 1) || (x == 1 && y == 2) || (x == 2 && y == 0) || (x == 3 && y == 3)

private theorem twoReverseLoopsGraph_not_mem_Reach : twoReverseLoopsGraph ∉ Reach := by
  rw [mem_Reach]
  intro h
  have hinv : ∀ {w : Fin 2}, Relation.ReflTransGen (graphAdj twoReverseLoopsGraph) 0 w → w = 0 := by
    intro w hw
    induction hw with
    | refl => rfl
    | @tail u w _ huw ih =>
      subst ih
      have hedge : ((0 : Fin 2) == 1 && w == 0 || (0 : Fin 2) == w) = true := huw
      revert hedge; fin_cases w <;> decide
  have h10 : (1 : Fin 2) = 0 := hinv h
  exact absurd h10 (by decide)

private theorem fourZigzagGraph_mem_Reach : fourZigzagGraph ∈ Reach := by
  rw [mem_Reach]
  have h02 : graphAdj fourZigzagGraph (0 : Fin 4) (2 : Fin 4) := by
    change ((0 : Fin 4) == 0 && (2 : Fin 4) == 2 || _ || _) = true; decide
  have h21 : graphAdj fourZigzagGraph (2 : Fin 4) (1 : Fin 4) := by
    change (_ || (2 : Fin 4) == 2 && (1 : Fin 4) == 1 || _) = true; decide
  have h13 : graphAdj fourZigzagGraph (1 : Fin 4) (3 : Fin 4) := by
    change (_ || _ || (1 : Fin 4) == 1 && (3 : Fin 4) == 3) = true; decide
  exact ((Relation.ReflTransGen.single h02).tail h21).tail h13

/-- Concrete directed, self-loop, non-monotone zigzag, and isolated-max `Reach` witnesses. -/
example :
    oneEdge true ∈ Reach ∧
    twoReverseLoopsGraph ∉ Reach ∧
    fourZigzagGraph ∈ Reach ∧
    fourCycleIsolatedMaxGraph ∉ Reach := by
  refine ⟨by
      rw [mem_Reach]
      exact Relation.ReflTransGen.single (by decide : ((0 : Fin 2) == 0 && (1 : Fin 2) == 1)),
    twoReverseLoopsGraph_not_mem_Reach,
    fourZigzagGraph_mem_Reach, ?_⟩
  rw [mem_Reach]
  intro h
  have hinv : ∀ {w : Fin 4},
      Relation.ReflTransGen (graphAdj fourCycleIsolatedMaxGraph) 0 w → w.val < 3 := by
    intro w hw
    induction hw with
    | refl => decide
    | @tail u w _ huw ih =>
      have hedge :
          ((u == 0 && w == 1) || (u == 1 && w == 2) ||
            (u == 2 && w == 0) || (u == 3 && w == 3)) = true := huw
      revert ih hedge; fin_cases u <;> fin_cases w <;> decide
  exact absurd (hinv h) (by decide)

@[instance_reducible]
private def threeEmptyGraph : Language.graph.Structure (Fin 3) where
  funMap f := isEmptyElim f
  RelMap | .adj, _ => False

@[instance_reducible]
private def threeBackEdgeGraph : Language.graph.Structure (Fin 3) where
  funMap f := isEmptyElim f
  RelMap | .adj, x => x 0 = 2 ∧ x 1 = 0

private def oneVertexSTCON : STCONInstance where
  n := 1; adj _ _ := false; s := 0; t := 0

private abbrev threePathSTCON : STCONInstance where
  n := 3; adj x y := (x == 2 && y == 1) || (x == 1 && y == 0); s := 2; t := 0

private abbrev threeReverseSTCON : STCONInstance where
  n := 3; adj x y := (x == 0 && y == 1) || (x == 1 && y == 2); s := 2; t := 0

/-- `STReach` endpoint normalization (`s = t` and `s ≠ t`) and `STCON ↔ Reach` instance bridges. -/
example :
    let hI := stReachToReachInterpretation.admissible_toDomainInterpretation (by decide)
    let M0 := mkMarkedGraph (by decide) threeEmptyGraph 1 1
    let Mpos := mkMarkedGraph (by decide) threeBackEdgeGraph 2 0
    let Mneg := mkMarkedGraph (by decide) threeBackEdgeGraph 0 2
    (stReachToReachInterpretation.toDomainInterpretation.map hI M0).size = 27 ∧
    stReachToReachInterpretation.toDomainInterpretation.map hI M0 ∈ Reach ∧
    stReachToReachInterpretation.toDomainInterpretation.map hI Mpos ∈ Reach ∧
    stReachToReachInterpretation.toDomainInterpretation.map hI Mneg ∉ Reach ∧
    oneVertexSTCON.toOrderedGraph.size = 3 ∧
    oneVertexSTCON.toOrderedGraph ∈ Reach ∧
    threePathSTCON.toOrderedGraph ∈ Reach ∧
    threeReverseSTCON.toOrderedGraph ∉ Reach ∧
    Reach.toSTCONInstance fourZigzagGraph ∈ STCON ∧
    Reach.toSTCONInstance twoReverseLoopsGraph ∉ STCON := by
  refine ⟨stReachToReachInterpretation.card_toDomainInterpretation _,
    by rw [mem_Reach_stReachToReachInterpretation, mem_STReach_mkMarkedGraph],
    by
      rw [mem_Reach_stReachToReachInterpretation, mem_STReach_mkMarkedGraph]
      exact Relation.ReflTransGen.single ⟨rfl, rfl⟩,
    ?_, rfl,
    by rw [STCONInstance.toOrderedGraph_mem_Reach, mem_STCON]; exact .refl,
    by
      rw [STCONInstance.toOrderedGraph_mem_Reach, mem_STCON]
      have h21 : threePathSTCON.Adj 2 1 := rfl
      have h10 : threePathSTCON.Adj 1 0 := rfl
      exact (Relation.ReflTransGen.single h21).tail h10,
    ?_,
    (Reach.toSTCONInstance_mem_STCON _).mpr fourZigzagGraph_mem_Reach,
    mt (Reach.toSTCONInstance_mem_STCON _).mp twoReverseLoopsGraph_not_mem_Reach⟩
  · rw [mem_Reach_stReachToReachInterpretation, mem_STReach_mkMarkedGraph]
    intro h
    have hinv : ∀ {w : Fin 3},
        Relation.ReflTransGen (fun x y : Fin 3 => threeBackEdgeGraph.RelMap Language.adj ![x, y])
          0 w → w = 0 := by
      intro w hw
      induction hw with
      | refl => rfl
      | @tail u w _ huw ih =>
        subst ih; rcases huw with ⟨h02, _⟩
        have h02' : (0 : Fin 3) = 2 := h02
        exact absurd h02' (by decide)
    exact absurd (hinv h) (by decide)
  · rw [STCONInstance.toOrderedGraph_mem_Reach, mem_STCON]
    intro h
    have hinv : ∀ {w : Fin 3}, Relation.ReflTransGen threeReverseSTCON.Adj 2 w → w = 2 := by
      intro w hw
      induction hw with
      | refl => rfl
      | @tail u w _ huw ih =>
        subst ih
        have hedge : (((2 : Fin 3) == 0 && w == 1) || ((2 : Fin 3) == 1 && w == 2)) = true := huw
        revert hedge; fin_cases w <;> decide
    exact absurd (hinv h) (by decide)

private def ReverseReach : Ordered.Query Language.graph :=
  {M | Relation.ReflTransGen (graphAdj M) M.maxElem 0}

private def transposeGraphInterpretation : FullTupleInterpretation Language.graph Language.graph 1
    where
  rel
    | .adj =>
      Relations.formula₂
        ((LHom.sumInl : Language.graph →ᴸ language Language.graph).onRelation Language.adj)
        (.var (1, 0)) (.var (0, 0))

/-- Non-positive `Reachᶜ` reduces to `Reach` via `NL`-completeness. -/
example : ¬TC.Positive reachSentence.neg true ∧ Reduces (Reachᶜ) Reach := by
  have htc : TCDefinable (Reachᶜ) :=
    ⟨reachSentence.neg, fun M => by
      rw [Set.mem_compl_iff, Operator.Formula.realize_neg, ← realize_reachSentence]⟩
  exact ⟨fun h => Bool.false_ne_true h.1,
    (reduces_Reach_iff_encodedLanguage_mem_NL graphVocabulary).mpr
      (htc.encodedLanguage_mem_NL graphVocabulary)⟩

/-- `ReverseReach ≤_fo Reach` pulls back `NL` membership. -/
example : ReverseReach.encodedLanguage graphVocabulary ∈ NL encStructure := by
  have hrev : Reduces ReverseReach Reach := by
    refine transposeGraphInterpretation.reduces (by decide) fun M => ?_
    let I := transposeGraphInterpretation
    let hI := I.admissible_toDomainInterpretation (by decide)
    have hc : (I.toDomainInterpretation.map hI M).size = M.size ^ 1 :=
      I.card_toDomainInterpretation M
    have hc1 : (I.toDomainInterpretation.map hI M).size = M.size := hc.trans (pow_one M.size)
    let e : Fin M.size ≃ Fin (I.toDomainInterpretation.map hI M).size := finCongr hc1.symm
    have hadj (x y : Fin M.size) :
        Function.swap (graphAdj M) x y ↔
          graphAdj (I.toDomainInterpretation.map hI M) (e x) (e y) := by
      rw [graphAdj, I.relMap_map_toDomainInterpretation (by decide)]
      change graphAdj M y x ↔
        (I.rel Language.adj).Realize
          (fun p => lexEquiv.symm (Fin.cast hc (![e x, e y] p.1)) p.2)
      have harg : (fun p : Fin 2 × Fin 1 =>
          lexEquiv.symm (Fin.cast hc (![e x, e y] p.1)) p.2) = fun p => ![x, y] p.1 := by
        funext ⟨a, j⟩
        have hj : j = 0 := Subsingleton.elim _ _
        subst hj
        have hlex (z : Fin M.size) : lexEquiv (fun _ : Fin 1 => z) = Fin.cast hc (e z) := by
          apply Fin.ext
          change lexRank (fun _ : Fin 1 => z) = z.val
          rw [lexRank_apply, Fin.sum_univ_one]
          simp
        change lexEquiv.symm (Fin.cast hc (![e x, e y] a)) 0 = ![x, y] a
        cases a using Fin.cases with
        | zero =>
          change lexEquiv.symm (Fin.cast hc (e x)) 0 = x
          rw [← hlex x, Equiv.symm_apply_apply]
        | succ a' =>
          have ha' : a' = 0 := Subsingleton.elim _ _
          subst ha'
          change lexEquiv.symm (Fin.cast hc (e y)) 0 = y
          rw [← hlex y, Equiv.symm_apply_apply]
      rw [harg]
      simp only [I, transposeGraphInterpretation, Formula.realize_rel₂, Term.realize_var,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rfl
    have he0 : e 0 = 0 := Fin.ext rfl
    have hemax : e M.maxElem = (I.toDomainInterpretation.map hI M).maxElem := by
      apply Fin.ext
      change M.size - 1 = (I.toDomainInterpretation.map hI M).size - 1
      rw [hc1]
    change Relation.ReflTransGen (graphAdj M) M.maxElem 0 ↔
      Relation.ReflTransGen (graphAdj (I.toDomainInterpretation.map hI M)) 0
        (I.toDomainInterpretation.map hI M).maxElem
    rw [← Relation.reflTransGen_swap, ← he0, ← hemax]
    exact reflTransGen_equiv_iff e hadj 0 M.maxElem
  exact hrev.encodedLanguage_mem_NL graphVocabulary graphVocabulary reach_encodedLanguage_mem_NL

/-- `ReverseReach` separates `twoReverseLoopsGraph` from `oneEdge true`. -/
example : twoReverseLoopsGraph ∈ ReverseReach ∧ oneEdge true ∉ ReverseReach := by
  refine ⟨Relation.ReflTransGen.single
      (by decide : ((1 : Fin 2) == 1 && (0 : Fin 2) == 0 || (1 : Fin 2) == (0 : Fin 2)) = true),
    ?_⟩
  intro h
  have hinv : ∀ {w : Fin 2}, Relation.ReflTransGen (graphAdj (oneEdge true)) 1 w → w = 1 := by
    intro w hw
    induction hw with
    | refl => rfl
    | @tail u w _ huw ih =>
      subst ih
      have hedge : ((1 : Fin 2) == 0 && w == 1) = true := huw
      revert hedge
      fin_cases w <;> decide
  have h01 : (0 : Fin 2) = 1 := hinv h
  exact absurd h01 (by decide)

end CslibFrontierTests.OrderedFagin
