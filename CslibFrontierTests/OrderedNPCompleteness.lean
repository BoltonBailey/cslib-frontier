/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Fagin.Ordered.Completeness
import CslibFrontier.Computability.Complexity.Fagin.Ordered.Problems
import CslibFrontier.Logics.FirstOrder.Basic
import CslibFrontier.Logics.FirstOrder.Ordered.Problems.IndependentSetReduction
import CslibFrontier.Logics.SecondOrder.Ordered.Grounding
import Mathlib.Tactic.FinCases

/-! # Ordered `NP`-completeness, `≤_qfp` problem reductions, and `cnfToOrdered` tests -/

set_option linter.privateModule false

namespace CslibFrontierTests.OrderedNPCompleteness

open FirstOrder Language Structure Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered
open Cslib.Complexity Turing.MultiTapeTM

private def mkOrderedCNF (n : ℕ) (hn : 2 ≤ n) (posRel negRel : Fin n → Fin n → Bool) :
    Ordered.Structure FO.cnf where
  size := n
  size_ge_two := hn
  input :=
    { funMap := fun f => isEmptyElim f
      RelMap
        | .pos, x => posRel (x 0) (x 1) = true
        | .neg, x => negRel (x 0) (x 1) = true }

private def mkOrderedGraph (n : ℕ) (hn : 2 ≤ n) (edge : Fin n → Fin n → Bool) :
    Ordered.Structure Language.graph where
  size := n
  size_ge_two := hn
  input :=
    { funMap := fun f => isEmptyElim f
      RelMap | .adj, x => edge (x 0) (x 1) = true }

private def mkOrderedSizedGraph (n : ℕ) (hn : 2 ≤ n) (edge : Fin n → Fin n → Bool)
    (sz : Fin n → Bool) : Ordered.Structure FO.sizedGraph where
  size := n
  size_ge_two := hn
  input :=
    { funMap := fun f => isEmptyElim f
      RelMap
        | .adj, x => edge (x 0) (x 1) = true
        | .size, x => sz (x 0) = true }

/-! ### 1. Grounding an order-dependent ESO sentence via `BIT`-free `≤_qfp` -/

private def forwardArc3 : Ordered.Structure Language.graph :=
  mkOrderedGraph 3 (by decide) fun u v => u == 0 && v == 2

private def backwardArc3 : Ordered.Structure Language.graph :=
  mkOrderedGraph 3 (by decide) fun u v => u == 2 && v == 0

private abbrev witnessArity : Unit → ℕ := fun _ => 1

private def ltRel : (Language.graph.sum ESO.orderLanguage).Relations 2 :=
  Sum.inr ESO.ltSym

private def adjRel : (Language.graph.sum ESO.orderLanguage).Relations 2 :=
  Sum.inl Language.adj

private def witRel :
    ((Language.graph.sum ESO.orderLanguage).sum (ESO.varLanguage witnessArity)).Relations 1 :=
  Sum.inr ⟨(), rfl⟩

private def forwardEdgeBody :
    ((Language.graph.sum ESO.orderLanguage).sum (ESO.varLanguage witnessArity)).Formula (Fin 2) :=
  (FO.rel₂ (LHom.sumInl.onRelation ltRel) 0 1) ⊓
    (FO.rel₂ (LHom.sumInl.onRelation adjRel) 0 1) ⊓
    (FO.rel₁ witRel 0) ⊓
    ∼(FO.rel₁ witRel 1)

private noncomputable abbrev forwardEdgeWitnessSentence :
    ESO.Sentence (Language.graph.sum ESO.orderLanguage) where
  Var := Unit
  arity := witnessArity
  matrix := FO.closeEx (Fin 2) forwardEdgeBody

private theorem realize_forwardEdgeWitnessSentence_iff (G : Ordered.Structure Language.graph) :
    (letI := ESO.varLanguage.structure (arity := fun _ : Unit => 2)
      (ESO.orderRelOfEquiv (Equiv.refl G));
      forwardEdgeWitnessSentence.Realize G) ↔
      ∃ x y : Fin G.size, x < y ∧ G.input.RelMap Language.adj ![x, y] := by
  let _ := ESO.varLanguage.structure (arity := fun _ : Unit => 2)
    (ESO.orderRelOfEquiv (Equiv.refl G))
  constructor
  · rintro ⟨R, hmat⟩
    let R' : ∀ i, Set (Fin (witnessArity i) → G) := R
    let _ := ESO.varLanguage.structure R'
    obtain ⟨u, hu⟩ := (FO.realize_closeEx (Fin 2) forwardEdgeBody).mp hmat
    rw [forwardEdgeBody] at hu
    simp only [Formula.realize_inf, Formula.realize_not, FO.realize_rel₂, FO.realize_rel₁] at hu
    exact ⟨u 0, u 1, hu.1.1.1, hu.1.1.2⟩
  · rintro ⟨x, y, hlt, hadj⟩
    let S : ∀ i, Set (Fin (witnessArity i) → G) := fun _ => {t | t 0 = x}
    refine ⟨S, ?_⟩
    let _ := ESO.varLanguage.structure S
    refine (FO.realize_closeEx (Fin 2) forwardEdgeBody).mpr ⟨![x, y], ?_⟩
    rw [forwardEdgeBody]
    simp only [Formula.realize_inf, Formula.realize_not, FO.realize_rel₂, FO.realize_rel₁]
    exact ⟨⟨⟨hlt, hadj⟩, rfl⟩, ne_of_gt hlt⟩

private def ForwardEdgeQuery : Ordered.Query Language.graph :=
  {G | ∃ x y : Fin G.size, x < y ∧ G.input.RelMap Language.adj ![x, y]}

/-- Grounding separates `forwardArc3` from its unordered-isomorphic control `backwardArc3` in both
`Ordered.SAT` and `Ordered.ThreeColorable`. -/
example :
    (let hI := forwardEdgeWitnessSentence.groundQFInterpretation.admissible_toDomainInterpretation
       forwardEdgeWitnessSentence.groundDim_pos
     forwardEdgeWitnessSentence.groundQFInterpretation.toDomainInterpretation.map
       hI forwardArc3 ∈ Ordered.SAT ∧
     forwardEdgeWitnessSentence.groundQFInterpretation.toDomainInterpretation.map
       hI backwardArc3 ∉ Ordered.SAT) ∧
    (∃ f : Ordered.Structure Language.graph → Ordered.Structure Language.graph,
      IsQFProjectionMap f ∧
      f forwardArc3 ∈ Ordered.ThreeColorable ∧
      f backwardArc3 ∉ Ordered.ThreeColorable) := by
  have hfwd : forwardArc3 ∈ ForwardEdgeQuery := ⟨(0 : Fin 3), (2 : Fin 3), by decide, rfl⟩
  have hbwd : backwardArc3 ∉ ForwardEdgeQuery := by
    rintro ⟨x, y, hlt, hadj⟩
    change Fin 3 at x y
    fin_cases x <;> fin_cases y
    all_goals first | exact absurd hlt (by decide) | exact absurd hadj Bool.false_ne_true
  have hred : QFProjectionReduces ForwardEdgeQuery Ordered.SAT :=
    qfProjectionReduces_SAT_of_orderSentence forwardEdgeWitnessSentence fun G =>
      (realize_forwardEdgeWitnessSentence_iff G).symm
  have hNP : ForwardEdgeQuery.encodedLanguage graphVocabulary ∈ NP encStructure :=
    (qfProjectionReduces_SAT_iff_encodedLanguage_mem_NP graphVocabulary).mp hred
  refine ⟨⟨(forwardEdgeWitnessSentence.mem_SAT_groundQFInterpretation forwardArc3).mpr
      ((realize_forwardEdgeWitnessSentence_iff forwardArc3).mpr hfwd),
    mt (forwardEdgeWitnessSentence.mem_SAT_groundQFInterpretation backwardArc3).mp
      (mt (realize_forwardEdgeWitnessSentence_iff backwardArc3).mp hbwd)⟩, ?_⟩
  obtain ⟨f, hf, hiff⟩ :=
    (qfProjectionReduces_ThreeColorable_iff_encodedLanguage_mem_NP graphVocabulary).mpr hNP
  exact ⟨f, hf, (hiff forwardArc3).mp hfwd, mt (hiff backwardArc3).mpr hbwd⟩

/-! ### 2. Concrete evaluation of `cnfToOrdered` and polytime round-trip -/

private def satSparseCNF : PL.CNF ℕ :=
  [ [(10, true), (25, false)], [(25, true)] ]

private def unsatUnitCNF : PL.CNF ℕ :=
  [ [(7, true)], [(7, false)] ]

/-- Concrete `cnfToOrdered` layouts on `[]`, `[[]]`, sparse satisfiable CNF, unit contradiction,
size-1 rejection, and bidirectional polytime round-trip. -/
example :
    cnfToOrdered ([] : PL.CNF ℕ) = ⟨2, [ [true, false, false, true], [true, false, false, true] ]⟩ ∧
    cnfToOrdered ([] : PL.CNF ℕ) ∈ Ordered.SAT.encodedLanguage FO.cnf.vocabulary ∧
    cnfToOrdered ([ [] ] : PL.CNF ℕ) =
      ⟨2, [ [false, false, false, true], [false, false, false, true] ]⟩ ∧
    cnfToOrdered ([ [] ] : PL.CNF ℕ) ∉ Ordered.SAT.encodedLanguage FO.cnf.vocabulary ∧
    cnfToOrderedSize satSparseCNF = 4 ∧
    cnfToOrdered satSparseCNF ∈ Ordered.SAT.encodedLanguage FO.cnf.vocabulary ∧
    cnfToOrderedSize unsatUnitCNF = 3 ∧
    cnfToOrdered unsatUnitCNF ∉ Ordered.SAT.encodedLanguage FO.cnf.vocabulary ∧
    (⟨1, [ [true], [true] ]⟩ : EncodedStructure) ∉ Ordered.SAT.encodedLanguage FO.cnf.vocabulary ∧
    (∃ (f : PL.CNF ℕ → EncodedStructure) (g : EncodedStructure → PL.CNF ℕ),
      ComputableInPolyTime f encCNF encStructure ∧
      ComputableInPolyTime g encStructure encCNF ∧
      g (f satSparseCNF) ∈ Cslib.Complexity.SAT ∧
      g (f unsatUnitCNF) ∉ Cslib.Complexity.SAT) := by
  have hsat : satSparseCNF ∈ Cslib.Complexity.SAT := ⟨fun v => v == 10 || v == 25, by decide⟩
  have hunsat : unsatUnitCNF ∉ Cslib.Complexity.SAT := by
    rw [Cslib.Complexity.mem_SAT]
    rintro ⟨σ, hσ⟩
    have ht := (PL.CNF.eval_eq_true_iff σ unsatUnitCNF).mp hσ [(7, true)] (by decide)
    have hf := (PL.CNF.eval_eq_true_iff σ unsatUnitCNF).mp hσ [(7, false)] (by decide)
    obtain ⟨⟨v₁, b₁⟩, hm₁, hs₁⟩ := (PL.Clause.eval_eq_true_iff σ [(7, true)]).mp ht
    obtain ⟨⟨v₂, b₂⟩, hm₂, hs₂⟩ := (PL.Clause.eval_eq_true_iff σ [(7, false)]).mp hf
    rcases List.mem_singleton.mp hm₁ with ⟨rfl, rfl⟩
    rcases List.mem_singleton.mp hm₂ with ⟨rfl, rfl⟩
    change σ 7 = true at hs₁; change σ 7 = false at hs₂
    rw [hs₁] at hs₂; exact Bool.false_ne_true hs₂.symm
  refine ⟨rfl, (cnfToOrdered_mem_iff []).mpr ⟨fun _ => false, rfl⟩, rfl, ?_, rfl,
    (cnfToOrdered_mem_iff satSparseCNF).mpr hsat, rfl,
    mt (cnfToOrdered_mem_iff unsatUnitCNF).mp hunsat,
    Query.not_mem_encodedLanguage_of_lt_two Ordered.SAT FO.cnf.vocabulary (by decide), ?_⟩
  · rw [cnfToOrdered_mem_iff, Cslib.Complexity.mem_SAT]
    rintro ⟨σ, hσ⟩
    have hcl := (PL.CNF.eval_eq_true_iff σ [ [] ]).mp hσ [] (List.mem_singleton_self _)
    obtain ⟨_, hmem, _⟩ := (PL.Clause.eval_eq_true_iff σ []).mp hcl
    exact List.not_mem_nil hmem
  · obtain ⟨f, hf, hiff_f⟩ := cnf_polyTimeReducible_orderedSAT
    obtain ⟨g, hg, hiff_g⟩ := orderedSAT_polyTimeReducible_cnf
    exact ⟨f, g, hf, hg,
      (hiff_g (f satSparseCNF)).mp ((hiff_f satSparseCNF).mp hsat),
      mt (fun h => (hiff_f unsatUnitCNF).mpr ((hiff_g (f unsatUnitCNF)).mpr h)) hunsat⟩

/-! ### 3. Concrete `FO.cnf`, graph 3-coloring, and `FO.sizedGraph` projection boundaries -/

private def twoFourLitSat : Ordered.Structure FO.cnf :=
  mkOrderedCNF 2 (by decide) (fun c x => c == 0 || x == 1) (fun c _ => c == 0)

private def twoUnsatUnits : Ordered.Structure FO.cnf :=
  mkOrderedCNF 2 (by decide) (fun c x => c == 0 && x == 0) (fun c x => c == 1 && x == 0)

private theorem twoFourLitSat_mem_SAT : twoFourLitSat ∈ Ordered.SAT :=
  ⟨fun x : Fin 2 => x = 1, fun c : Fin 2 =>
    ⟨(1 : Fin 2), .inl ⟨by fin_cases c <;> (change _ = true; decide), rfl⟩⟩⟩

private theorem twoUnsatUnits_not_mem_SAT : twoUnsatUnits ∉ Ordered.SAT := by
  rintro ⟨A, hA⟩
  obtain ⟨x0, ⟨h0, hx0⟩ | ⟨h0, -⟩⟩ := hA (0 : Fin 2)
  · have rx0 : x0 = (0 : Fin 2) := by
      change Fin 2 at x0; fin_cases x0
      · rfl
      · exact absurd h0 (by change ¬_ = true; decide)
    subst rx0
    obtain ⟨x1, ⟨h1, -⟩ | ⟨h1, hnx1⟩⟩ := hA (1 : Fin 2)
    · change Fin 2 at x1; fin_cases x1 <;> exact absurd h1 (by change ¬_ = true; decide)
    · have rx1 : x1 = (0 : Fin 2) := by
        change Fin 2 at x1; fin_cases x1
        · rfl
        · exact absurd h1 (by change ¬_ = true; decide)
      subst rx1; exact hnx1 hx0
  · change Fin 2 at x0; fin_cases x0 <;> exact absurd h0 (by change ¬_ = true; decide)

/-- Wide 4-literal CNF (`∉ ThreeSAT`) vs unit contradiction under `satToThreeSATInterpretation`
(`Fin 32`), `satToIndependentSetInterpretation` (`Fin 16`), and `satToColoringInterpretation`
(`Fin 64`). -/
example :
    twoFourLitSat ∉ Ordered.ThreeSAT ∧
    (let hI := satToThreeSATInterpretation.admissible_toDomainInterpretation (by decide)
     let Mpos := satToThreeSATInterpretation.toDomainInterpretation.map hI twoFourLitSat
     let Mneg := satToThreeSATInterpretation.toDomainInterpretation.map hI twoUnsatUnits
     Mpos.size = 32 ∧ FO.cnf.IsThreeCNF Mneg ∧
       Mpos ∈ Ordered.ThreeSAT ∧ Mneg ∉ Ordered.ThreeSAT) ∧
    (let hI := satToIndependentSetInterpretation.admissible_toDomainInterpretation (by decide)
     let Gpos := satToIndependentSetInterpretation.toDomainInterpretation.map hI twoFourLitSat
     let Gneg := satToIndependentSetInterpretation.toDomainInterpretation.map hI twoUnsatUnits
     Gpos.size = 16 ∧ Gpos ∈ Ordered.IndependentSet ∧ Gneg ∉ Ordered.IndependentSet) ∧
    (let hI := satToColoringInterpretation.admissible_toDomainInterpretation (by decide)
     let Cpos := satToColoringInterpretation.toDomainInterpretation.map hI twoFourLitSat
     let Cneg := satToColoringInterpretation.toDomainInterpretation.map hI twoUnsatUnits
     Cpos.size = 64 ∧ (Cneg ⊨ Theory.simpleGraph) ∧
       Cpos ∈ Ordered.SimpleThreeColorable ∧ Cneg ∉ Ordered.SimpleThreeColorable) := by
  refine ⟨?_,
    ⟨satToThreeSATInterpretation.card_toDomainInterpretation _,
      isThreeCNF_satToThreeSAT twoUnsatUnits,
      (mem_ThreeSAT_satToThreeSATInterpretation _).mpr twoFourLitSat_mem_SAT,
      mt (mem_ThreeSAT_satToThreeSATInterpretation _).mp twoUnsatUnits_not_mem_SAT⟩,
    ⟨satToIndependentSetInterpretation.card_toDomainInterpretation _,
      (mem_IndependentSet_satToIndependentSetInterpretation _).mpr twoFourLitSat_mem_SAT,
      mt (mem_IndependentSet_satToIndependentSetInterpretation _).mp twoUnsatUnits_not_mem_SAT⟩,
    ⟨satToColoringInterpretation.card_toDomainInterpretation _,
      simpleGraph_satToColoring twoUnsatUnits,
      (mem_SimpleThreeColorable_satToColoringInterpretation _).mpr twoFourLitSat_mem_SAT,
      mt (mem_SimpleThreeColorable_satToColoringInterpretation _).mp twoUnsatUnits_not_mem_SAT⟩⟩
  rintro ⟨h3, -⟩
  have hc0 : (FO.cnf.literals (0 : Fin twoFourLitSat.size)).encard ≤ 3 := h3 0
  have huniv : FO.cnf.literals (0 : Fin twoFourLitSat.size) = Set.univ := by
    ext ⟨b, x⟩
    simp only [Set.mem_univ, iff_true, FO.cnf.mem_literals]
    change Fin 2 at x
    cases b <;> fin_cases x <;> (change _ = true; decide)
  rw [huniv] at hc0
  have hcard : (Set.univ : Set (Bool × Fin twoFourLitSat.size)).encard = 4 := by
    change (Set.univ : Set (Bool × Fin 2)).encard = 4
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]; decide
  rw [hcard] at hc0; exact absurd hc0 (by decide)

private def threeDirectedArc : Ordered.Structure Language.graph :=
  mkOrderedGraph 3 (by decide) fun x y => x == 0 && y == 1

private def twoSelfLoop : Ordered.Structure Language.graph :=
  mkOrderedGraph 2 (by decide) fun x y => x == 0 && y == 0

private def threeTriangle : Ordered.Structure Language.graph :=
  mkOrderedGraph 3 (by decide) fun x y => x != y

private def fourClique : Ordered.Structure Language.graph :=
  mkOrderedGraph 4 (by decide) fun x y => x != y

/-- Directed arc, self-loop, `K₃`, and `K₄` separate `ThreeColorable` and `SimpleThreeColorable`. -/
example :
    threeDirectedArc ∈ Ordered.ThreeColorable ∧
    threeDirectedArc ∉ Ordered.SimpleThreeColorable ∧
    twoSelfLoop ∉ Ordered.ThreeColorable ∧
    threeTriangle ∈ Ordered.SimpleThreeColorable ∧
    fourClique ∉ Ordered.ThreeColorable := by
  refine ⟨⟨id, fun x y hxy heq => ?_⟩, fun ⟨hsimple, _⟩ => ?_,
    fun ⟨f, hf⟩ => hf (0 : Fin 2) (0 : Fin 2) (by
        change _ = true
        decide) rfl,
    ?_, fun ⟨f, hf⟩ => ?_⟩
  · subst heq
    have hfalse : ((x == 0 && x == 1) : Bool) = true := hxy
    change Fin 3 at x
    revert hfalse
    fin_cases x <;> decide
  · rw [Theory.simpleGraph_model_iff] at hsimple
    obtain ⟨_, ⟨hsymm⟩⟩ := hsimple
    have h10 : RelMap (M := threeDirectedArc) Language.adj ![(1 : Fin 3), (0 : Fin 3)] :=
      hsymm (0 : Fin 3) (1 : Fin 3) (by
        change _ = true
        decide)
    change ((1 : Fin 3) == 0 && (0 : Fin 3) == 1) = true at h10
    exact absurd h10 (by decide)
  · refine ⟨?_, ⟨id, fun x y hxy heq => ?_⟩⟩
    · rw [Theory.simpleGraph_model_iff]
      refine ⟨⟨fun x : Fin 3 => ?_⟩, ⟨fun (x y : Fin 3) hxy => ?_⟩⟩
      · change ¬((x : Fin 3) != x) = true
        fin_cases x <;> decide
      · change ((x : Fin 3) != y) = true at hxy
        change ((y : Fin 3) != x) = true
        revert hxy
        fin_cases x <;> fin_cases y <;> decide
    · subst heq
      change Fin 3 at x
      have hfalse : ((x : Fin 3) != x) = true := hxy
      revert hfalse
      fin_cases x <;> decide
  · have hinj : Function.Injective f := fun (x : Fin 4) (y : Fin 4) hxy => by
      by_contra hne
      exact hf x y (bne_iff_ne.mpr hne) hxy
    exact absurd (Fintype.card_le_of_injective f hinj) (by decide)

private def k2EmptySize : Ordered.Structure FO.sizedGraph :=
  mkOrderedSizedGraph 2 (by decide) (fun x y => x != y) (fun _ => false)

private def k2FullSize : Ordered.Structure FO.sizedGraph :=
  mkOrderedSizedGraph 2 (by decide) (fun x y => x != y) (fun _ => true)

private def loopOnlyFullSize : Ordered.Structure FO.sizedGraph :=
  mkOrderedSizedGraph 2 (by decide) (fun x y => x == 0 && y == 0) (fun _ => true)

private theorem mem_zero_and_one_of_ncard_two {s : Set (Fin 2)} (hs : s.ncard = 2) :
    (0 : Fin 2) ∈ s ∧ (1 : Fin 2) ∈ s := by
  by_contra hnot
  by_cases h0 : (0 : Fin 2) ∈ s
  · have h1 : (1 : Fin 2) ∉ s := fun h1 => hnot ⟨h0, h1⟩
    have hle := Set.ncard_le_ncard (t := {(0 : Fin 2)}) (fun x hx => by
      fin_cases x
      · exact Set.mem_singleton _
      · exact absurd hx h1)
    simp only [Set.ncard_singleton] at hle; omega
  · have hle := Set.ncard_le_ncard (t := {(1 : Fin 2)}) (fun x hx => by
      fin_cases x
      · exact absurd hx h0
      · exact Set.mem_singleton _)
    simp only [Set.ncard_singleton] at hle; omega

/-- `FO.sizedGraph` boundaries (`size = ∅`, `size = univ`) and diagonal loop suppression in
`complementEdgesInterpretation`. -/
example :
    let hI := complementEdgesInterpretation.admissible_toDomainInterpretation one_pos
    k2EmptySize ∈ Ordered.IndependentSet ∧
    k2EmptySize ∈ Ordered.Clique ∧
    k2EmptySize ∉ Ordered.VertexCover ∧
    k2FullSize ∉ Ordered.IndependentSet ∧
    k2FullSize ∈ Ordered.Clique ∧
    k2FullSize ∈ Ordered.VertexCover ∧
    loopOnlyFullSize ∈ Ordered.IndependentSet ∧
    complementEdgesInterpretation.toDomainInterpretation.map hI loopOnlyFullSize ∈ Ordered.Clique ∧
    complementEdgesInterpretation.toDomainInterpretation.map hI loopOnlyFullSize ∉
      Ordered.IndependentSet := by
  have hempty : {x : k2EmptySize | RelMap FO.sizedGraph.size ![x]} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact Bool.false_ne_true
  have hfull : {x : k2FullSize | RelMap FO.sizedGraph.size ![x]} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rfl
  have hloopFull : {x : loopOnlyFullSize | RelMap FO.sizedGraph.size ![x]} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rfl
  have hind : loopOnlyFullSize ∈ Ordered.IndependentSet := by
    refine ⟨Set.univ, by rw [hloopFull], fun (x : Fin 2) _ (y : Fin 2) _ hne hloop => ?_⟩
    have hx0 : x = (0 : Fin 2) ∧ y = (0 : Fin 2) := by
      change ((x : Fin 2) == 0 && (y : Fin 2) == 0) = true at hloop
      revert hloop
      fin_cases x <;> fin_cases y <;> decide
    rcases hx0 with ⟨rfl, rfl⟩
    exact hne rfl
  refine ⟨⟨∅, by rw [hempty], Set.pairwise_empty _⟩,
    ⟨∅, by rw [hempty], Set.pairwise_empty _⟩, ?_, ?_,
    ⟨Set.univ, by rw [hfull], fun (x : Fin 2) _ (y : Fin 2) _ hne => bne_iff_ne.mpr hne⟩,
    ⟨Set.univ, by rw [hfull], fun x _ _ _ => .inl (Set.mem_univ x)⟩,
    hind, (mem_Clique_complementEdgesInterpretation loopOnlyFullSize).mpr hind, ?_⟩
  · rintro ⟨s, hs, hcov⟩
    rw [hempty, Set.ncard_empty, Set.ncard_eq_zero] at hs
    subst hs
    rcases hcov (0 : Fin 2) (1 : Fin 2) (by decide : (0 : Fin 2) ≠ (1 : Fin 2))
      (by
        change _ = true
        decide) with h | h <;> exact h
  · rintro ⟨s, hs, hind'⟩
    have hcard : s.ncard = 2 := by
      rw [hs, hfull, Set.ncard_univ, Nat.card_eq_fintype_card]
      decide
    obtain ⟨h0, h1⟩ := mem_zero_and_one_of_ncard_two hcard
    exact hind' h0 h1 (by decide : (0 : Fin 2) ≠ (1 : Fin 2)) (by
      change _ = true
      decide)
  · rw [mem_IndependentSet_complementEdgesInterpretation]
    rintro ⟨s, hs, hclq⟩
    have hcard : s.ncard = 2 := by
      rw [hs, hloopFull, Set.ncard_univ, Nat.card_eq_fintype_card]
      decide
    obtain ⟨h0, h1⟩ := mem_zero_and_one_of_ncard_two hcard
    have h01 : RelMap (M := loopOnlyFullSize) FO.sizedGraph.adj ![(0 : Fin 2), (1 : Fin 2)] :=
      hclq h0 h1 (by decide : (0 : Fin 2) ≠ (1 : Fin 2))
    change ((0 : Fin 2) == 0 && (1 : Fin 2) == 0) = true at h01
    exact absurd h01 (by decide)

/-- Concrete `n = 2` verification that `satToIndependentSetInterpretation` emits an irreflexive,
symmetric (simple) graph on both satisfiable (`twoFourLitSat`) and unsatisfiable (`twoUnsatUnits`)
inputs. -/
example :
    let hI := satToIndependentSetInterpretation.admissible_toDomainInterpretation (by decide)
    let Gpos := satToIndependentSetInterpretation.toDomainInterpretation.map hI twoFourLitSat
    let Gneg := satToIndependentSetInterpretation.toDomainInterpretation.map hI twoUnsatUnits
    (∀ x : Gpos, ¬ RelMap FO.sizedGraph.adj ![x, x]) ∧
    (∀ x y : Gpos, RelMap FO.sizedGraph.adj ![x, y] → RelMap FO.sizedGraph.adj ![y, x]) ∧
    (∀ x : Gneg, ¬ RelMap FO.sizedGraph.adj ![x, x]) ∧
    (∀ x y : Gneg, RelMap FO.sizedGraph.adj ![x, y] → RelMap FO.sizedGraph.adj ![y, x]) :=
  ⟨irrefl_adj_satToIndependentSetInterpretation twoFourLitSat,
    fun _ _ h => symm_adj_satToIndependentSetInterpretation twoFourLitSat h,
    irrefl_adj_satToIndependentSetInterpretation twoUnsatUnits,
    fun _ _ h => symm_adj_satToIndependentSetInterpretation twoUnsatUnits h⟩

private def oneWayArcOne : Ordered.Structure FO.sizedGraph :=
  mkOrderedSizedGraph 2 (by decide) (fun x y => x == 0 && y == 1) (fun x => x == 0)

private def oneWayArcFull : Ordered.Structure FO.sizedGraph :=
  mkOrderedSizedGraph 2 (by decide) (fun x y => x == 0 && y == 1) (fun _ => true)

private def loopAndArcOne : Ordered.Structure FO.sizedGraph :=
  mkOrderedSizedGraph 2 (by decide) (fun x y => x == 0) (fun x => x == 0)

/-- Boundary witness for the non-symmetric, loop-ignoring `FO.sizedGraph` convention:
`Ordered.IndependentSet` accepts non-symmetric graphs and vertices with self-loops when
`|size| = 1`, while a single one-way arc still prevents `{0, 1}` from being either an independent
set or a clique when `|size| = 2`. -/
example :
    RelMap (M := oneWayArcOne) FO.sizedGraph.adj ![(0 : Fin 2), 1] ∧
    ¬ RelMap (M := oneWayArcOne) FO.sizedGraph.adj ![(1 : Fin 2), 0] ∧
    RelMap (M := loopAndArcOne) FO.sizedGraph.adj ![(0 : Fin 2), 0] ∧
    oneWayArcOne ∈ Ordered.IndependentSet ∧
    loopAndArcOne ∈ Ordered.IndependentSet ∧
    oneWayArcFull ∉ Ordered.IndependentSet ∧
    oneWayArcFull ∉ Ordered.Clique := by
  have hszOne (M : Ordered.Structure FO.sizedGraph)
      (hM : ∀ x : M, RelMap FO.sizedGraph.size ![x] ↔ x = (0 : Fin M.size)) :
      {x : M | RelMap FO.sizedGraph.size ![x]} = {(0 : Fin M.size)} := by
    ext x
    exact hM x
  have hszFull : {x : oneWayArcFull | RelMap FO.sizedGraph.size ![x]} = Set.univ := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; rfl
  refine ⟨rfl, Bool.false_ne_true, rfl,
    ⟨{(0 : Fin 2)}, congrArg Set.ncard (hszOne oneWayArcOne (fun _ => beq_iff_eq)).symm,
      Set.pairwise_singleton _ _⟩,
    ⟨{(0 : Fin 2)}, congrArg Set.ncard (hszOne loopAndArcOne (fun _ => beq_iff_eq)).symm,
      Set.pairwise_singleton _ _⟩,
    ?_, ?_⟩
  · rintro ⟨s, hs, hind⟩
    have hcard : s.ncard = 2 := by
      rw [hs, hszFull, Set.ncard_univ, Nat.card_eq_fintype_card]; decide
    obtain ⟨h0, h1⟩ := mem_zero_and_one_of_ncard_two hcard
    exact hind h0 h1 (by decide : (0 : Fin 2) ≠ (1 : Fin 2)) rfl
  · rintro ⟨s, hs, hclq⟩
    have hcard : s.ncard = 2 := by
      rw [hs, hszFull, Set.ncard_univ, Nat.card_eq_fintype_card]; decide
    obtain ⟨h0, h1⟩ := mem_zero_and_one_of_ncard_two hcard
    exact Bool.false_ne_true (hclq h1 h0 (by decide : (1 : Fin 2) ≠ (0 : Fin 2)))

end CslibFrontierTests.OrderedNPCompleteness
