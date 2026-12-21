/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- module: exempt (imports non-module CslibFrontierTests.RelationalZeroOneLaw)
-- upstream: local-only (tests)

import CslibFrontier.Logics.FirstOrder.ZeroOneLaw.BinomialRandomGraph
import CslibFrontier.Logics.FirstOrder.ZeroOneLaw.Relational
import CslibFrontierTests.RelationalZeroOneLaw

/-!
# First-order zero-one law boundary tests for binomial and Bernoulli random structures

Consolidated boundary counterexamples (`p = 0`, `p = 1`, and nullary relation symbols) for
first-order zero-one laws.
-/

namespace CslibFrontierTests.BinomialZeroOneLaw

open FirstOrder Language Structure Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.graph
open MeasureTheory unitInterval Filter
open scoped SimpleGraph
open Cslib.ForMathlib.SimpleGraph (radoGraph)

/-! ### The law at `p = 1/3` -/

/-- The edge probability `1/3`. -/
noncomputable def third : I := ⟨1 / 3, by norm_num, by norm_num⟩

theorem third_pos : 0 < (third : ℝ) := by
  change (0 : ℝ) < 1 / 3
  norm_num

theorem third_lt_one : (third : ℝ) < 1 := by
  change (1 / 3 : ℝ) < 1
  norm_num

/-- The sentence "there is a triangle". -/
noncomputable def hasTriangle : Language.graph.Sentence :=
  closeEx (Fin 3)
    (rel₂ adj (0 : Fin 3) 1 ⊓ rel₂ adj (1 : Fin 3) 2 ⊓ rel₂ adj (0 : Fin 3) 2)

/-- The Rado graph has the triangle `0, 1, 3`, so `G(n, 1/3)` has a triangle with probability
tending to `1`. -/
example : Tendsto (fun n => G(Fin n, third).real {G | Satisfies G hasTriangle}) atTop (nhds 1) := by
  rw [tendsto_binomialRandom_real_one_iff_radoGraph third_pos third_lt_one]
  let := radoGraph.structure
  change Sentence.Realize ℕ hasTriangle
  rw [hasTriangle, realize_closeEx]
  refine ⟨![0, 1, 3], ?_⟩
  simp only [Formula.realize_inf, realize_rel₂]
  exact ⟨⟨(by decide : radoGraph.Adj 0 1), (by decide : radoGraph.Adj 1 3)⟩,
    (by decide : radoGraph.Adj 0 3)⟩

/-- The sentence "there are no edges". -/
noncomputable def noEdges : Language.graph.Sentence :=
  closeAll (Fin 2) ∼(rel₂ adj (0 : Fin 2) 1)

/-- The Rado graph has the edge `0 1`, so `G(n, 1/3)` has no edges with probability tending to
`0`. -/
example : Tendsto (fun n => G(Fin n, third).real {G | Satisfies G noEdges}) atTop (nhds 0) := by
  rw [tendsto_binomialRandom_real_zero_iff_radoGraph third_pos third_lt_one]
  let := radoGraph.structure
  change ¬Sentence.Realize ℕ noEdges
  rw [noEdges, realize_closeAll]
  intro h
  have := h ![0, 1]
  simp only [Formula.realize_not, realize_rel₂] at this
  exact this (by decide : radoGraph.Adj 0 1)

/-- The extension axioms hold almost surely in `G(n, 1/3)`, as at `p = 1/2`. -/
example : Tendsto (fun n => G(Fin n, third).real
    {G | Satisfies G (extensionAxiom 2 ![true, false])}) atTop (nhds 1) :=
  tendsto_binomialRandom_real_extensionAxiom third_pos third_lt_one 2 _

/-- The almost-sure sentences of `G(n, 1/3)` and `G(n, 1/2)` agree. -/
example (φ : Language.graph.Sentence) :
    Tendsto (fun n => G(Fin n, third).real {G | Satisfies G φ}) atTop (nhds 1) ↔
      Tendsto (fun n => randomGraphProb n fun G => Satisfies G φ) atTop (nhds 1) :=
  tendsto_binomialRandom_real_one_iff_tendsto_randomGraphProb third_pos third_lt_one φ

/-! ### The Rado-graph characterization needs `0 < p < 1` -/

/-- `G(n, 0)` is the empty graph, which violates the extension axiom "every vertex has a neighbour"
once `n ≥ 1`. -/
theorem binomialRandom_zero_real_extensionAxiom {n : ℕ} (hn : 1 ≤ n) :
    G(Fin n, 0).real {G | Satisfies G (extensionAxiom 1 fun _ => true)} = 0 := by
  rw [SimpleGraph.binomialRandom_zero, Measure.dirac_real_apply, Set.indicator_of_notMem]
  rw [Set.mem_ofPred_eq, satisfies_extensionAxiom_iff]
  intro h
  obtain ⟨z, -, hz⟩ := h (fun _ => ⟨0, hn⟩) (fun i j _ => Subsingleton.elim i j)
  exact (SimpleGraph.bot_adj _ _).1 ((hz 0).2 rfl)

/-- At `p = 0` the Rado-graph characterization fails: the Rado graph satisfies "every vertex has a
neighbour", yet its probability in `G(n, 0)` does not tend to `1`. -/
example : ¬(Tendsto (fun n => G(Fin n, 0).real
      {G | Satisfies G (extensionAxiom 1 fun _ => true)}) atTop (nhds 1) ↔
    Satisfies radoGraph (extensionAxiom 1 fun _ => true)) := by
  rw [iff_iff_implies_and_implies, not_and_or]
  refine Or.inr fun h => ?_
  have h0 : Tendsto (fun n => G(Fin n, 0).real
      {G | Satisfies G (extensionAxiom 1 fun _ => true)}) atTop (nhds 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (binomialRandom_zero_real_extensionAxiom hn).symm)
  exact zero_ne_one (tendsto_nhds_unique h0 (h (satisfies_extensionAxiom_radoGraph 1 _)))

/-- `G(n, 1)` is the complete graph, which violates the extension axiom "every vertex has a
non-neighbour" once `n ≥ 1`. -/
theorem binomialRandom_one_real_extensionAxiom {n : ℕ} (hn : 1 ≤ n) :
    G(Fin n, 1).real {G | Satisfies G (extensionAxiom 1 fun _ => false)} = 0 := by
  rw [SimpleGraph.binomialRandom_one, Measure.dirac_real_apply, Set.indicator_of_notMem]
  rw [Set.mem_ofPred_eq, satisfies_extensionAxiom_iff]
  intro h
  obtain ⟨z, hz, hadj⟩ := h (fun _ => ⟨0, hn⟩) (fun i j _ => Subsingleton.elim i j)
  exact Bool.false_ne_true ((hadj 0).1 ((SimpleGraph.top_adj _ _).2 (hz 0)))

/-- At `p = 1` the Rado-graph characterization fails: the Rado graph satisfies "every vertex has a
non-neighbour", yet its probability in `G(n, 1)` does not tend to `1`. -/
example : ¬(Tendsto (fun n => G(Fin n, 1).real
      {G | Satisfies G (extensionAxiom 1 fun _ => false)}) atTop (nhds 1) ↔
    Satisfies radoGraph (extensionAxiom 1 fun _ => false)) := by
  rw [iff_iff_implies_and_implies, not_and_or]
  refine Or.inr fun h => ?_
  have h0 : Tendsto (fun n => G(Fin n, 1).real
      {G | Satisfies G (extensionAxiom 1 fun _ => false)}) atTop (nhds 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (binomialRandom_one_real_extensionAxiom hn).symm)
  exact zero_ne_one (tendsto_nhds_unique h0 (h (satisfies_extensionAxiom_radoGraph 1 _)))

/-! ### `G(n, 1/2)` is the uniform random graph -/

/-- The edge probability `1/2`. -/
noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- In `G(2, 1/2)` the only potential edge is present with probability `1/2`, as in the uniform
random graph. -/
example : G(Fin 2, half).real {G | G.Adj 0 1} = 1 / 2 := by
  rw [binomialRandom_real_eq_randomGraphProb rfl]
  exact randomGraphProb_adj (by decide)

end CslibFrontierTests.BinomialZeroOneLaw

namespace CslibFrontierTests.BernoulliZeroOneLaw

open FirstOrder Language Structure Cslib.Logic.FO Filter
open scoped unitInterval

/-- The constant probability `1/3`. -/
noncomputable def third : I := ⟨1 / 3, by norm_num, by norm_num⟩

theorem third_mem : 0 < (third : ℝ) ∧ (third : ℝ) < 1 := by
  simp only [third]
  norm_num

/-- "Some element has a loop." -/
noncomputable def someLoop : Language.graph.Sentence :=
  closeEx (Fin 1) (rel₂ adj (0 : Fin 1) 0)

theorem realize_someLoop {M : Type*} [Language.graph.Structure M] :
    M ⊨ someLoop ↔ ∃ z : M, RelMap adj ![z, z] := by
  rw [someLoop, realize_closeEx]
  exact ⟨fun ⟨v, h⟩ => ⟨v 0, by rwa [realize_rel₂] at h⟩,
    fun ⟨z, h⟩ => ⟨fun _ => z, by rwa [realize_rel₂]⟩⟩

/-- The extension axiom with `k = 0` and the pattern "loop" proves that some element has a
loop. -/
theorem extensionTheory_models_someLoop :
    Relational.extensionTheory Language.graph ⊨ᵇ someLoop := by
  rw [Theory.models_sentence_iff]
  intro M
  obtain ⟨z, -, hz⟩ := Relational.model_extensionTheory_iff.1 M.is_model 0 (fun _ => true)
    Fin.elim0 (fun i => i.elim0)
  refine realize_someLoop.2 ⟨z, ?_⟩
  convert (hz ⟨⟨⟨2, adj⟩, ![0, 0]⟩, ⟨0, rfl⟩⟩).2 rfl using 2
  funext i
  fin_cases i <;> rfl

/-- The extension axiom with `k = 0` and the pattern "no loop" proves that some element has no
loop. -/
theorem extensionTheory_models_someNoLoop :
    Relational.extensionTheory Language.graph ⊨ᵇ
      (closeEx (Fin 1) (rel₂ adj (0 : Fin 1) 0).not : Language.graph.Sentence) := by
  rw [Theory.models_sentence_iff]
  intro M
  obtain ⟨z, -, hz⟩ := Relational.model_extensionTheory_iff.1 M.is_model 0 (fun _ => false)
    Fin.elim0 (fun i => i.elim0)
  rw [realize_closeEx]
  refine ⟨fun _ => z, ?_⟩
  rw [Formula.realize_not, realize_rel₂]
  intro h
  have := (hz ⟨⟨⟨2, adj⟩, ![0, 0]⟩, ⟨0, rfl⟩⟩).1
  refine Bool.false_ne_true (this ?_)
  convert h using 2
  funext i
  fin_cases i <;> rfl

/-! ### The law for the language of graphs at `p = 1/3` -/

example (φ : Language.graph.Sentence) :
    Tendsto (fun n => sentenceProb (bernoulliStructure (fun _ => third) n) φ) atTop (nhds 0) ∨
      Tendsto (fun n => sentenceProb (bernoulliStructure (fun _ => third) n) φ) atTop
        (nhds 1) :=
  Relational.bernoulliStructure_zero_one_law (fun _ => third_mem) φ

/-- Some element has a loop, almost surely: the extension theory proves it. -/
example : Tendsto (fun n => sentenceProb (bernoulliStructure (fun _ => third) n) someLoop) atTop
    (nhds 1) :=
  (Relational.tendsto_sentenceProb_bernoulliStructure_one_iff (fun _ => third_mem) _).2
    extensionTheory_models_someLoop

/-- "No element has a loop", the irreflexivity axiom of simple graphs, fails almost surely: the
extension theory refutes it. -/
example : Tendsto (fun n => sentenceProb (bernoulliStructure (fun _ => third) n)
    (adj.irreflexive : Language.graph.Sentence)) atTop (nhds 0) := by
  rw [Relational.tendsto_sentenceProb_bernoulliStructure_zero_iff (fun _ => third_mem),
    Theory.models_sentence_iff]
  intro M
  obtain ⟨z, hz⟩ :=
    realize_someLoop.1 (Theory.models_sentence_iff.1 extensionTheory_models_someLoop M)
  rw [Sentence.realize_not, Relations.realize_irreflexive, irrefl_def]
  exact fun h => h hz

/-- The almost-sure sentences do not depend on `p`. -/
example (φ : Language.graph.Sentence) :
    Tendsto (fun n => sentenceProb (bernoulliStructure (fun _ => third) n) φ) atTop (nhds 1) ↔
      Tendsto (fun n => sentenceProb (uniformStructure n) φ) atTop (nhds 1) :=
  Relational.tendsto_sentenceProb_bernoulliStructure_one_iff_uniformStructure
    (fun _ => third_mem) φ

/-! ### Exact probabilities and the bridge at `p = 1/2` -/

/-- At `p = 1/3` the edge `0 → 1` on `Fin 3` is present with probability exactly `1/3`. -/
example : structProb (bernoulliStructure (fun _ => third) 3)
    (fun S => @RelMap Language.graph (Fin 3) S 2 adj ![0, 1]) = 1 / 3 :=
  structProb_bernoulliStructure_relMap _ adj ![0, 1]

/-- At `p = 1/2` the random structure is the uniform random structure. -/
example (n : ℕ) :
    bernoulliStructure (L := Language.graph) (fun _ => ⟨1 / 2, by norm_num, by norm_num⟩) n =
      uniformStructure n :=
  bernoulliStructure_eq_uniformStructure (fun _ => rfl) n

/-! ### The characterization needs `0 < p` -/

/-- With edge probability `0` no element has a loop, so `someLoop` has probability `0` for every
`n`. -/
theorem sentenceProb_someLoop_zero (n : ℕ) :
    sentenceProb (bernoulliStructure (L := Language.graph) (fun _ => 0) n) someLoop = 0 := by
  refine le_antisymm ?_ (structProb_nonneg _ _)
  calc _ ≤ structProb (bernoulliStructure (L := Language.graph) (fun _ => 0) n)
        (fun S => ∃ z ∈ (Finset.univ : Finset (Fin n)), @RelMap _ _ S 2 adj ![z, z]) :=
        structProb_mono fun S h => by
          obtain ⟨z, hz⟩ := (@realize_someLoop (Fin n) S).1 h
          exact ⟨z, Finset.mem_univ _, hz⟩
    _ ≤ ∑ z : Fin n, structProb (bernoulliStructure (L := Language.graph) (fun _ => 0) n)
        (fun S => @RelMap _ _ S 2 adj ![z, z]) := structProb_exists_le _ _ _
    _ = 0 := by
        simp only [structProb_bernoulliStructure_relMap, Set.Icc.coe_zero, Finset.sum_const_zero]

/-- So with `p = 0` a consequence of the extension theory does not hold almost surely: the
characterization of the almost-sure sentences needs `0 < p`. -/
example : Relational.extensionTheory Language.graph ⊨ᵇ someLoop ∧
    ¬Tendsto (fun n => sentenceProb (bernoulliStructure (L := Language.graph) (fun _ => 0) n)
      someLoop) atTop (nhds 1) := by
  refine ⟨extensionTheory_models_someLoop, fun h => ?_⟩
  simp only [sentenceProb_someLoop_zero] at h
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h)

/-! ### The characterization needs `p < 1` -/

/-- With edge probability `1` every element has a loop, so "some element has no loop" has
probability `0` for every `n`. -/
theorem sentenceProb_someNoLoop_one (n : ℕ) :
    sentenceProb (bernoulliStructure (L := Language.graph) (fun _ => 1) n)
      (closeEx (Fin 1) (rel₂ adj (0 : Fin 1) 0).not) = 0 := by
  refine le_antisymm ?_ (structProb_nonneg _ _)
  calc _ ≤ structProb (bernoulliStructure (L := Language.graph) (fun _ => 1) n)
        (fun S => ∃ z ∈ (Finset.univ : Finset (Fin n)), ¬@RelMap _ _ S 2 adj ![z, z]) :=
        structProb_mono fun S h => by
          let := S
          rw [realize_closeEx] at h
          obtain ⟨v, hv⟩ := h
          rw [Formula.realize_not, realize_rel₂] at hv
          exact ⟨v 0, Finset.mem_univ _, hv⟩
    _ ≤ ∑ z : Fin n, structProb (bernoulliStructure (L := Language.graph) (fun _ => 1) n)
        (fun S => ¬@RelMap _ _ S 2 adj ![z, z]) := structProb_exists_le _ _ _
    _ = 0 := by
        simp only [structProb_not, structProb_bernoulliStructure_relMap, Set.Icc.coe_one,
          sub_self, Finset.sum_const_zero]

/-- So with `p = 1` a consequence of the extension theory does not hold almost surely: the
characterization of the almost-sure sentences needs `p < 1`. -/
example : Relational.extensionTheory Language.graph ⊨ᵇ
      (closeEx (Fin 1) (rel₂ adj (0 : Fin 1) 0).not : Language.graph.Sentence) ∧
    ¬Tendsto (fun n => sentenceProb (bernoulliStructure (L := Language.graph) (fun _ => 1) n)
      (closeEx (Fin 1) (rel₂ adj (0 : Fin 1) 0).not)) atTop (nhds 1) := by
  refine ⟨extensionTheory_models_someNoLoop, fun h => ?_⟩
  simp only [sentenceProb_someNoLoop_one] at h
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h)

/-! ### No nullary symbols is needed -/

open CslibFrontierTests.RelationalZeroOneLaw in
/-- A nullary relation symbol of probability `1/3` holds with probability exactly `1/3` for every
`n`. -/
example (n : ℕ) : sentenceProb (bernoulliStructure (L := nullaryLang) (fun _ => third) n)
    (Relations.formula NullaryRel.r Fin.elim0) = 1 / 3 :=
  sentenceProb_bernoulliStructure_nullary _ _ n

open CslibFrontierTests.RelationalZeroOneLaw in
/-- So the law fails for that vocabulary. -/
example : ¬∀ φ : nullaryLang.Sentence,
    Tendsto (fun n => sentenceProb (bernoulliStructure (fun _ => third) n) φ) atTop (nhds 0) ∨
      Tendsto (fun n => sentenceProb (bernoulliStructure (fun _ => third) n) φ) atTop
        (nhds 1) :=
  not_zero_one_law_bernoulliStructure_of_nullary NullaryRel.r third_mem.1 third_mem.2

end CslibFrontierTests.BernoulliZeroOneLaw
