/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Hierarchy.BinaryTreeWitness
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Nullstellensatz

/-!
# Degree-component border closure and conditional Valiant hierarchy step

This module defines the Zariski degree-component border closure over `AlgebraicClosure F` via
Mathlib's `MvPolynomial.zeroLocus` and `MvPolynomial.vanishingIdeal` (`DegreeMonomial`,
`coeffVector`, `degreeModelClosure`, `DegreeBorderAtMost`), proves scalar-extension preservation
and exact-to-border reductions (`polynomialBorderFormula_of_mem_VF`,
`polynomialBorderABP_of_mem_VBP`, `polynomialBorderCircuit_of_mem_VP`), and combines the
unconditional upper bounds (`pathContractionFamily_mem_VBP`,
`completeBinaryTreesContractionFamily_mem_VP`, `valiant_hierarchy_with_VP_ssubset_VNP`) with the
border lower-bound interface (`GraphBorderNecessity`) as a conditional step toward the strict
Valiant hierarchy `VF F ⊂ VBP F ⊂ VP F ⊂ VNP F`
(`valiant_hierarchy_strict_of_graphBorderNecessity`).

## Relationship to Laurent-series border circuits

`CslibFrontier.Computability.Circuit.Arithmetic.DegreeComponentBorder` defines a Laurent-series
approximation predicate `ApproximatedWithinDegree` for arithmetic circuits. Here, matching
[OpenAI2026ValiantHierarchy], `DegreeBorderAtMost` uses the Zariski closure
`MvPolynomial.zeroLocus _ (MvPolynomial.vanishingIdeal _ _)` of attainable degree-`d` coefficient
vectors over `AlgebraicClosure F`, which is stated uniformly for formulas, affine ABPs, and
circuits and admits an exact separating-equation characterization (`not_degreeBorderAtMost_iff`).

## Open boundary

The inclusions `VF K ⊆ VBP K ⊆ VP K ⊆ VNP K`, the field-level separation
`VF F ⊆ VBP F ⊆ VP F ⊂ VNP F`, the witness upper bounds (`pathContractionFamily_mem_VBP`,
`completeBinaryTreesContractionFamily_mem_VP`), the structural lower bounds
(`path_component_unbounded`, `completeBinaryTrees_not_boundedCutwidth`), and the exact-to-border
reductions are all **unconditional**. The strict lower bounds `VF F ⊂ VBP F` and `VBP F ⊂ VP F`
in `valiant_hierarchy_strict_of_graphBorderNecessity` are **conditional** on
`GraphBorderNecessity F` (discharging `GraphBorderNecessity F` from Euclidean spectral flats
remains open under #18394 and #8623).

## Main definitions

* `Cslib.Circuits.Arithmetic.Hierarchy.DegreeMonomial`, `coeffVector`, `degreeModelClosure`,
  `DegreeBorderAtMost`: Zariski degree-component border closure over `AlgebraicClosure F` via
  `MvPolynomial.zeroLocus` and `MvPolynomial.vanishingIdeal`.
* `Cslib.Circuits.Arithmetic.Hierarchy.HasFormulaSize`, `HasAffineABPSize`, `HasCircuitSize`:
  exact size-bounded model predicates for formulas, affine ABPs, and circuits.
* `Cslib.Circuits.Arithmetic.Hierarchy.GraphFamily.PolynomialBorderFormula`,
  `PolynomialBorderABP`, `PolynomialBorderCircuit`: polynomial degree-component border complexity
  predicates for graph contraction families.
* `Cslib.Circuits.Arithmetic.Hierarchy.GraphBorderNecessity`: the formula and affine-ABP
  border-necessity interface of the graph-family classification.

## Main results

* `Cslib.Circuits.Arithmetic.Hierarchy.not_degreeBorderAtMost_iff`: separating polynomial equation
  characterization of Zariski degree-component border lower bounds.
* `Cslib.Circuits.Arithmetic.Hierarchy.GraphFamily.polynomialBorderFormula_of_mem_VF`,
  `polynomialBorderABP_of_mem_VBP`, `polynomialBorderCircuit_of_mem_VP`: exact membership in
  `VF`, `VBP`, or `VP` implies polynomial degree-component border size.
* `Cslib.Circuits.Arithmetic.Hierarchy.path_not_polynomialBorderFormula_of_necessity`,
  `completeBinaryTrees_not_polynomialBorderABP_of_necessity`: conditional border lower bounds for
  paths and complete binary trees.
* `Cslib.Circuits.Arithmetic.Hierarchy.valiant_hierarchy_strict_of_graphBorderNecessity`:
  conditional step toward `VF F ⊂ VBP F ⊂ VP F ⊂ VNP F` together with the corresponding border
  lower bounds for paths and complete binary trees under `GraphBorderNecessity F` (#18394).

## References

* [OpenAI, *Paths, Trees, and Grids Separate Valiant's Hierarchy*][OpenAI2026ValiantHierarchy],
  source revision `d8a83e95f2784780115951f4e26343f0de305676` (`OAI.Hierarchy.{DegreeBorder,
  ModelBorder,GraphClassification,GraphWitnessSeparation,Conditional}`)
-/

public section

namespace Cslib.Circuits.Arithmetic.Hierarchy

open Cslib.Circuits MvPolynomial

universe u v

/-! ### Zariski degree-component border closure -/

section DegreeBorder

/-- Exponent vectors of total degree `d` on variable index type `σ`. -/
abbrev DegreeMonomial (σ : Type*) (d : ℕ) :=
  {m : σ →₀ ℕ // m.degree = d}

/-- Coefficient vector of the degree-`d` homogeneous component of `p`. -/
@[expose] noncomputable def coeffVector {σ K : Type*} [CommSemiring K] (d : ℕ)
    (p : MvPolynomial σ K) : DegreeMonomial σ d → K :=
  fun m => p.coeff m.val

/-- Zariski closure (via `MvPolynomial.zeroLocus` and `MvPolynomial.vanishingIdeal`) of the
attainable degree-`d` coefficient vectors of a size-bounded model
`model : ℕ → MvPolynomial σ K → Prop` at size budget `s`. -/
@[expose] noncomputable def degreeModelClosure {σ K : Type*} [Field K]
    (model : ℕ → MvPolynomial σ K → Prop) (d s : ℕ) : Set (DegreeMonomial σ d → K) :=
  MvPolynomial.zeroLocus K (MvPolynomial.vanishingIdeal K (coeffVector d '' {q | model s q}))

/-- A polynomial `f` over `F` admits degree-`d` border complexity at most `s` in `model` if its
scalar extension to `AlgebraicClosure F` has degree-`d` coefficient vector in
`degreeModelClosure model d s`. -/
@[expose] def DegreeBorderAtMost {σ : Type*} {F : Type u} [Field F]
    (model : ℕ → MvPolynomial σ (AlgebraicClosure F) → Prop) (d s : ℕ)
    (f : MvPolynomial σ F) : Prop :=
  coeffVector d (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f) ∈
    degreeModelClosure model d s

/-- Exact realization implies membership in `degreeModelClosure` at the same budget. -/
theorem mem_degreeModelClosure_of_exact {σ K : Type*} [Field K]
    {model : ℕ → MvPolynomial σ K → Prop} {d s : ℕ} {q : MvPolynomial σ K} (h : model s q) :
    coeffVector d q ∈ degreeModelClosure model d s :=
  MvPolynomial.zeroLocus_vanishingIdeal_le _ ⟨q, h, rfl⟩

/-- Exact realization after scalar extension to `AlgebraicClosure F` implies `DegreeBorderAtMost`
at the same budget. -/
theorem degreeBorderAtMost_of_exact_map {σ : Type*} {F : Type u} [Field F]
    {model : ℕ → MvPolynomial σ (AlgebraicClosure F) → Prop} {d s : ℕ} {f : MvPolynomial σ F}
    (h : model s (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f)) :
    DegreeBorderAtMost model d s f :=
  mem_degreeModelClosure_of_exact h

/-- A pointwise simulation between exact models induces inclusion of their degree-component
closures. -/
theorem degreeModelClosure_mono {σ K : Type*} [Field K]
    {model other : ℕ → MvPolynomial σ K → Prop} {d s t : ℕ}
    (h : ∀ q, model s q → other t q) :
    degreeModelClosure model d s ⊆ degreeModelClosure other d t :=
  MvPolynomial.zeroLocus_anti_mono
    (MvPolynomial.vanishingIdeal_anti_mono (Set.image_mono fun q hq => h q hq))

/-- Monotonicity of `DegreeBorderAtMost` under model simulations. -/
theorem DegreeBorderAtMost.mono {σ : Type*} {F : Type u} [Field F]
    {model other : ℕ → MvPolynomial σ (AlgebraicClosure F) → Prop} {d s t : ℕ}
    {f : MvPolynomial σ F} (h : DegreeBorderAtMost model d s f)
    (hmodel : ∀ q, model s q → other t q) : DegreeBorderAtMost other d t f :=
  degreeModelClosure_mono hmodel h

/-- A degree-component border lower bound holds if and only if there is a multivariate polynomial
equation over `AlgebraicClosure F` vanishing on all size-`s` outputs of `model` and nonvanishing
on `f`. -/
theorem not_degreeBorderAtMost_iff {σ : Type*} {F : Type u} [Field F]
    (model : ℕ → MvPolynomial σ (AlgebraicClosure F) → Prop) (d s : ℕ)
    (f : MvPolynomial σ F) :
    ¬ DegreeBorderAtMost model d s f ↔
      ∃ q : MvPolynomial (DegreeMonomial σ d) (AlgebraicClosure F),
        (∀ g, model s g → MvPolynomial.eval (coeffVector d g) q = 0) ∧
        MvPolynomial.eval
          (coeffVector d (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) f)) q ≠ 0 := by
  classical
  have haeval (x : DegreeMonomial σ d → AlgebraicClosure F)
      (q : MvPolynomial (DegreeMonomial σ d) (AlgebraicClosure F)) :
      MvPolynomial.aeval x q = MvPolynomial.eval x q := by
    rw [MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval₂_id]
  simp only [DegreeBorderAtMost, degreeModelClosure, MvPolynomial.mem_zeroLocus_iff,
    MvPolynomial.mem_vanishingIdeal_iff, Set.forall_mem_image, haeval, not_forall]
  constructor
  · rintro ⟨q, hq, hx⟩
    exact ⟨q, fun g hg => hq hg, hx⟩
  · rintro ⟨q, hq, hx⟩
    exact ⟨q, fun {g} hg => hq g hg, hx⟩

end DegreeBorder

/-! ### Exact size predicates and scalar-extension preservation -/

section ExactModels

variable {K : Type u} {L : Type v} [CommSemiring K] [CommSemiring L] {n : ℕ}

/-- `p` is computed by an arithmetic formula over `K` of size at most `s`. -/
@[expose] def HasFormulaSize (s : ℕ) (p : MvPolynomial (Fin n) K) : Prop :=
  ∃ F : Formula (arithSignature K) n, F.arithPoly = p ∧ F.size ≤ s

/-- `p` is computed by an affine ABP over `K` of total size at most `s`. -/
@[expose] def HasAffineABPSize (s : ℕ) (p : MvPolynomial (Fin n) K) : Prop :=
  ∃ (m : ℕ) (P : AffineABP K n m), P.polynomial = p ∧ P.size ≤ s

/-- `p` is computed by a single-output arithmetic circuit over `K` of size at most `s`. -/
@[expose] def HasCircuitSize (s : ℕ) (p : MvPolynomial (Fin n) K) : Prop :=
  ∃ c : Circuit (arithSignature K) n 1, c.polynomial 0 = p ∧ c.size ≤ s

/-- Scalar extension preserves `HasFormulaSize`. -/
theorem HasFormulaSize.map (f : K →+* L) {s : ℕ} {p : MvPolynomial (Fin n) K}
    (h : HasFormulaSize s p) : HasFormulaSize s (MvPolynomial.map f p) := by
  obtain ⟨F, rfl, hsz⟩ := h
  exact ⟨F.mapOp (ArithOp.map f), arithPoly_mapOp_ringHom f F, by simpa using hsz⟩

/-- Scalar extension preserves `HasAffineABPSize`. -/
theorem HasAffineABPSize.map (f : K →+* L) {s : ℕ} {p : MvPolynomial (Fin n) K}
    (h : HasAffineABPSize s p) : HasAffineABPSize s (MvPolynomial.map f p) := by
  obtain ⟨m, P, rfl, hsz⟩ := h
  exact ⟨m, P.map f, P.polynomial_map f, by simpa using hsz⟩

/-- Scalar extension preserves `HasCircuitSize`. -/
theorem HasCircuitSize.map (f : K →+* L) {s : ℕ} {p : MvPolynomial (Fin n) K}
    (h : HasCircuitSize s p) : HasCircuitSize s (MvPolynomial.map f p) := by
  obtain ⟨c, rfl, hsz⟩ := h
  exact ⟨c.mapOp (ArithOp.map f), Circuit.polynomial_mapOp_ringHom f c 0,
    by simpa [Circuit.size_mapOp] using hsz⟩

/-- Formula-to-ABP compilation at the individual polynomial level. -/
theorem HasFormulaSize.hasAffineABPSize {s : ℕ} {p : MvPolynomial (Fin n) K}
    (h : HasFormulaSize s p) : HasAffineABPSize (5 * s + 5) p := by
  obtain ⟨F, rfl, hsz⟩ := h
  obtain ⟨m, P, hval, hsize⟩ := Formula.exists_affineABP F
  exact ⟨m, P, hval, by omega⟩

/-- ABP-to-circuit simulation at the individual polynomial level. -/
theorem HasAffineABPSize.hasCircuitSize {s : ℕ} {p : MvPolynomial (Fin n) K}
    (h : HasAffineABPSize s p) : HasCircuitSize (s * (3 * n + 4) + 2) p := by
  obtain ⟨m, P, rfl, hsz⟩ := h
  obtain ⟨c, hc, hsize⟩ := P.exists_circuit
  have hedge : P.edgeCount ≤ s := (Nat.le_add_left _ _).trans hsz
  exact ⟨c, hc, hsize.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hedge) 2)⟩

end ExactModels

/-! ### Graph-family border predicates and exact-to-border reductions -/

namespace GraphFamily

variable (G : GraphFamily) (F : Type u) [Field F]

/-- `G` has polynomial degree-component border formula size over `F`. -/
@[expose] def PolynomialBorderFormula : Prop :=
  ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n,
    DegreeBorderAtMost HasFormulaSize (Fintype.card (G n).V) (s n) ((G n).contractionPoly F n)

/-- `G` has polynomial degree-component border affine ABP size over `F`. -/
@[expose] def PolynomialBorderABP : Prop :=
  ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n,
    DegreeBorderAtMost HasAffineABPSize (Fintype.card (G n).V) (s n) ((G n).contractionPoly F n)

/-- `G` has polynomial degree-component border circuit size over `F`. -/
@[expose] def PolynomialBorderCircuit : Prop :=
  ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n,
    DegreeBorderAtMost HasCircuitSize (Fintype.card (G n).V) (s n) ((G n).contractionPoly F n)

/-- Exact membership `contractionFamily F G ∈ VF F` implies `G.PolynomialBorderFormula F`. -/
theorem polynomialBorderFormula_of_mem_VF (h : contractionFamily F G ∈ VF F) :
    G.PolynomialBorderFormula F := by
  obtain ⟨_, fam, hsz, hpoly⟩ := h
  refine ⟨fun n => (fam n).size, hsz, fun n => ?_⟩
  exact degreeBorderAtMost_of_exact_map
    (HasFormulaSize.map (algebraMap F (AlgebraicClosure F)) ⟨fam n, hpoly n, le_rfl⟩)

/-- Exact membership `contractionFamily F G ∈ VBP F` implies `G.PolynomialBorderABP F`. -/
theorem polynomialBorderABP_of_mem_VBP (h : contractionFamily F G ∈ VBP F) :
    G.PolynomialBorderABP F := by
  obtain ⟨_, m, P, hsz, hpoly⟩ := h
  refine ⟨fun n => (P n).size, hsz, fun n => ?_⟩
  exact degreeBorderAtMost_of_exact_map
    (HasAffineABPSize.map (algebraMap F (AlgebraicClosure F)) ⟨m n, P n, hpoly n, le_rfl⟩)

/-- Exact membership `contractionFamily F G ∈ VP F` implies `G.PolynomialBorderCircuit F`. -/
theorem polynomialBorderCircuit_of_mem_VP (h : contractionFamily F G ∈ VP F) :
    G.PolynomialBorderCircuit F := by
  obtain ⟨_, c, hsz, hpoly⟩ := h
  refine ⟨fun n => (c n).size, hsz, fun n => ?_⟩
  exact degreeBorderAtMost_of_exact_map
    (HasCircuitSize.map (algebraMap F (AlgebraicClosure F)) ⟨c n, hpoly n, le_rfl⟩)

end GraphFamily

/-! ### Graph-family border necessity interface and conditional hierarchy step -/

/-- The formula and affine-ABP degree-component border necessity interface of
[OpenAI2026ValiantHierarchy]: polynomial degree-component border size over `AlgebraicClosure F`
forces bounded components for formulas and bounded cutwidth for affine ABPs. -/
structure GraphBorderNecessity (F : Type u) [Field F] : Prop where
  /-- Polynomial border formula size forces bounded connected components. -/
  formula : ∀ G : GraphFamily, G.PolynomialOrder → G.PolynomialBorderFormula F →
    G.BoundedComponents
  /-- Polynomial border affine ABP size forces bounded cutwidth. -/
  abp : ∀ G : GraphFamily, G.PolynomialOrder → G.PolynomialBorderABP F → G.BoundedCutwidth

/-- Conditional on the formula border-necessity hypothesis, the path contraction family has no
polynomial-size degree-component border formula over `F`. -/
theorem path_not_polynomialBorderFormula_of_necessity (F : Type u) [Field F]
    (hForm : ∀ G : GraphFamily, G.PolynomialOrder → G.PolynomialBorderFormula F →
      G.BoundedComponents) :
    ¬ GraphFamily.PolynomialBorderFormula IncidenceGraph.path F := fun h =>
  IncidenceGraph.path_component_unbounded
    (hForm IncidenceGraph.path IncidenceGraph.path_polynomialOrder h)

/-- Conditional on the affine-ABP border-necessity hypothesis, the complete binary tree contraction
family has no polynomial-size degree-component border affine ABP over `F`. -/
theorem completeBinaryTrees_not_polynomialBorderABP_of_necessity (F : Type u) [Field F]
    (hABP : ∀ G : GraphFamily, G.PolynomialOrder → G.PolynomialBorderABP F → G.BoundedCutwidth) :
    ¬ completeBinaryTrees.PolynomialBorderABP F := fun h =>
  completeBinaryTrees_not_boundedCutwidth
    (hABP completeBinaryTrees completeBinaryTrees_polynomialOrder h)

/-- Conditional on the formula border-necessity hypothesis, the path contraction family lies
outside `VF F`. -/
theorem pathContractionFamily_not_mem_VF_of_necessity (F : Type u) [Field F]
    (hForm : ∀ G : GraphFamily, G.PolynomialOrder → G.PolynomialBorderFormula F →
      G.BoundedComponents) :
    contractionFamily F IncidenceGraph.path ∉ VF F := fun h =>
  path_not_polynomialBorderFormula_of_necessity F hForm
    (GraphFamily.polynomialBorderFormula_of_mem_VF IncidenceGraph.path F h)

/-- Conditional on the affine-ABP border-necessity hypothesis, the complete binary tree contraction
family lies outside `VBP F`. -/
theorem completeBinaryTreesContractionFamily_not_mem_VBP_of_necessity (F : Type u) [Field F]
    (hABP : ∀ G : GraphFamily, G.PolynomialOrder → G.PolynomialBorderABP F → G.BoundedCutwidth) :
    contractionFamily F completeBinaryTrees ∉ VBP F := fun h =>
  completeBinaryTrees_not_polynomialBorderABP_of_necessity F hABP
    (GraphFamily.polynomialBorderABP_of_mem_VBP completeBinaryTrees F h)

/-- Conditional step toward the strict Valiant arithmetic hierarchy of [OpenAI2026ValiantHierarchy]
under #18394: assuming `GraphBorderNecessity F`, over any field `F` the strict chain
`VF F ⊂ VBP F ⊂ VP F ⊂ VNP F` holds, witnessed by `IncidenceGraph.path` (unconditionally in
`VBP F`) and `completeBinaryTrees` (unconditionally in `VP F`), together with
`Cslib.Circuits.Arithmetic.VP_ssubset_VNP`, and the two lower bounds strengthen to
degree-component border lower bounds over `AlgebraicClosure F`. Discharging `GraphBorderNecessity F`
from Euclidean spectral flats remains open under #18394 and #8623. -/
theorem valiant_hierarchy_strict_of_graphBorderNecessity (F : Type u) [Field F]
    (hNec : GraphBorderNecessity F) :
    (VF F ⊂ VBP F ∧ VBP F ⊂ VP F ∧ VP F ⊂ VNP F) ∧
      ¬ GraphFamily.PolynomialBorderFormula IncidenceGraph.path F ∧
      ¬ completeBinaryTrees.PolynomialBorderABP F :=
  ⟨valiant_strict_inclusions_of_witnesses F
      ⟨contractionFamily F IncidenceGraph.path,
        pathContractionFamily_mem_VBP F,
        pathContractionFamily_not_mem_VF_of_necessity F hNec.formula⟩
      ⟨contractionFamily F completeBinaryTrees,
        completeBinaryTreesContractionFamily_mem_VP F,
        completeBinaryTreesContractionFamily_not_mem_VBP_of_necessity F hNec.abp⟩,
    path_not_polynomialBorderFormula_of_necessity F hNec.formula,
    completeBinaryTrees_not_polynomialBorderABP_of_necessity F hNec.abp⟩

end Cslib.Circuits.Arithmetic.Hierarchy
