/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Reduction.LinearApproximation
public import CslibFrontier.Logics.SecondOrder.Encoding
public import Mathlib.ModelTheory.Complexity
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# MAX NP and MAX SNP

A solution interprets a fixed block of relation variables. Its value is the sum, over a finite
list of counted quantifier-free blocks, of the number of tuples of input elements for which there
is a witness tuple satisfying the block's matrix in the expanded structure. This is the
maximization form of finite conjunctions of `∃ S ∀ x ∃ y φ` clauses in
[Papadimitriou and Yannakakis, §1, pp. 426-427][PapadimitriouYannakakis1991]. The generating
classes `MaxNP0` and `MaxSNP0` classify native optimization problems over relational structures,
with `MaxSNP0` forbidding existential first-order witness tuples; `MaxNP` and `MaxSNP` are their
closures under L-reductions (following the
[Complexity Zoo](https://complexityzoo.net/Complexity_Zoo:M#maxsnp) naming convention for
MAX SNP₀ vs. MAX SNP).

## Scope

The input and solution use the library's enumerated relation tables. `MaxNP0` and `MaxSNP0`
classify native optimization problems by their feasibility and values on these encodings, while
`MaxNP` and `MaxSNP` classify arbitrary `NPOptimizationProblem`s via L-reductions into those
generating classes. The generating predicates use an existing NPO certificate for the problem being
described; compiling a formula into such a certificate is not done here.

## Main definitions

* `Cslib.Complexity.MaxNPBlock`: one counted quantifier-free block with the lengths of its counted
  and witness tuples.
* `Cslib.Complexity.MaxNPFormula`: the arities of the solution relations and a finite list of
  counted blocks whose satisfied tuple counts are summed.
* `Cslib.Complexity.MaxNPBlock.score`, `Cslib.Complexity.MaxNPFormula.score`,
  `Cslib.Complexity.MaxNPFormula.Describes`: per-block and summed objective values, and the
  statement that a formula describes a native optimization problem.
* `Cslib.Complexity.MaxNP0`, `Cslib.Complexity.MaxNP`, `Cslib.Complexity.MaxSNP0`,
  `Cslib.Complexity.MaxSNP`: the generating classes and their L-reduction closures.

## Main results

Only definitions and their basic closure properties are provided; approximability and
completeness results for these classes are not proved here.

* `Cslib.Complexity.MaxNPBlock.score_le_pow`, `Cslib.Complexity.MaxNPFormula.score_le_sum_pow`:
  per-block and summed upper bounds on the objective value.
* `Cslib.Complexity.MaxSNP0.maxNP0`, `Cslib.Complexity.MaxNP0.maxNP`,
  `Cslib.Complexity.MaxSNP0.maxSNP`, `Cslib.Complexity.MaxSNP.maxNP`: inclusions among the
  generating classes and their L-reduction closures.
* `Cslib.Complexity.MaxNP.of_lReduction`, `Cslib.Complexity.MaxSNP.of_lReduction`: MAX NP and
  MAX SNP are closed under L-reduction to their members.
-/

@[expose] public section

namespace Cslib.Complexity

open FirstOrder Cslib.Logic Turing.MultiTapeTM

/-- A single counted quantifier-free block of a MAX NP formula, specifying the lengths of its
counted and existential witness tuples together with its quantifier-free matrix over the expanded
relational language. -/
structure MaxNPBlock (L : Language.{0, 0}) {relationCount : ℕ}
    (arity : Fin relationCount → ℕ) where
  /-- The number of coordinates in the tuple counted by this block. -/
  counted : ℕ
  /-- The number of coordinates in the existential first-order witness of this block. -/
  witnesses : ℕ
  /-- The formula evaluated at the counted and witness tuples. -/
  matrix : (L.sum (ESO.varLanguage arity)).Formula (Fin counted ⊕ Fin witnesses)
  /-- The matrix is quantifier-free. -/
  matrix_isQF : matrix.IsQF

namespace MaxNPBlock

variable {L : Language.{0, 0}} [L.IsRelational] {relationCount : ℕ} {arity : Fin relationCount → ℕ}

/-- Count the tuples admitting a witness for one block under these solution relation tables. -/
noncomputable def score (b : MaxNPBlock L arity) (v : Vocabulary L) (a : EncodedStructure)
    (tables : List (List Bool)) : ℕ :=
  letI := v.decode a
  letI := (ESO.varLanguage.vocabulary arity (Equiv.refl _)).decode ⟨a.card, tables⟩
  Nat.card {x : Fin b.counted → Fin a.card //
    ∃ y : Fin b.witnesses → Fin a.card, b.matrix.Realize (Sum.elim x y)}

/-- A single block's score never exceeds the total number of counted tuples on the domain. -/
theorem score_le_pow (b : MaxNPBlock L arity) (v : Vocabulary L) (a : EncodedStructure)
    (tables : List (List Bool)) : b.score v a tables ≤ a.card ^ b.counted := by
  have hcard : Nat.card (Fin b.counted → Fin a.card) = a.card ^ b.counted := by simp
  rw [score, ← hcard]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

end MaxNPBlock

/-- A MAX NP objective formula: the arities of the solution relations and a finite list of counted
quantifier-free blocks whose satisfied tuple counts are summed
[Papadimitriou and Yannakakis, §1, pp. 426-427][PapadimitriouYannakakis1991]. -/
structure MaxNPFormula (L : Language.{0, 0}) where
  /-- The number of relation variables that constitute the solution. -/
  relationCount : ℕ
  /-- The arity of each solution relation. -/
  arity : Fin relationCount → ℕ
  /-- The counted quantifier-free blocks whose satisfied tuple counts are summed. -/
  blocks : List (MaxNPBlock L arity)

namespace MaxNPFormula

variable {L : Language.{0, 0}} [L.IsRelational]

/-- The native encoding of well-formed input structures over `v`: `encStructure`, the
cardinality in unary followed by the framed list of truth tables in the order of `v`. -/
abbrev encInput (v : Vocabulary L) : {a : EncodedStructure // v.WellFormed a} ↪ List Bool :=
  (Function.Embedding.subtype _).trans encStructure

/-- A description uses only well-formed input structures and tables for the solution relations.
A solution is the framed list of the raw truth tables of the solution relations. -/
abbrev OptimizationProblem (v : Vocabulary L) :=
  NPOptimizationProblem (encInput v) (encList encBits)

/-- The table vocabulary for the relations selected by a solution. -/
abbrev solutionVocabulary (φ : MaxNPFormula L) : Vocabulary (ESO.varLanguage φ.arity) :=
  ESO.varLanguage.vocabulary φ.arity (Equiv.refl _)

/-- Count the tuples admitting a witness, summed across all blocks under these solution relation
tables. -/
noncomputable def score (φ : MaxNPFormula L) (v : Vocabulary L) (a : EncodedStructure)
    (tables : List (List Bool)) : ℕ :=
  (φ.blocks.map fun b => b.score v a tables).sum

/-- The score never exceeds the sum of domain-tuple counts across the formula's blocks. -/
theorem score_le_sum_pow (φ : MaxNPFormula L) (v : Vocabulary L) (a : EncodedStructure)
    (tables : List (List Bool)) :
    φ.score v a tables ≤ (φ.blocks.map fun b => a.card ^ b.counted).sum := by
  rw [score]
  induction φ.blocks with
  | nil => exact le_rfl
  | cons b bs ih => exact Nat.add_le_add (b.score_le_pow v a tables) ih

/-- The formula describes the feasible solution tables and their objective values. -/
def Describes (φ : MaxNPFormula L) {v : Vocabulary L} (A : OptimizationProblem v) : Prop :=
  A.goal = .maximize ∧
    (∀ a tables, A.Feasible a tables ↔ φ.solutionVocabulary.WellFormed ⟨a.val.card, tables⟩) ∧
    ∀ a tables, A.Feasible a tables → A.value (a, tables) = φ.score v a.val tables

end MaxNPFormula

/-- The generating MAX NP class (`MAX NP₀`): native optimization problems over relational
structures described by a `MaxNPFormula` whose blocks may use existential first-order witnesses
[Papadimitriou and Yannakakis, §1, pp. 426-427][PapadimitriouYannakakis1991]. -/
def MaxNP0 {L : Language.{0, 0}} [L.IsRelational] {v : Vocabulary L}
    (A : MaxNPFormula.OptimizationProblem v) : Prop :=
  ∃ φ : MaxNPFormula L, φ.Describes A

/-- MAX NP is the L-reduction closure of the generating class `MaxNP0`. -/
def MaxNP {α β : Type} {encI : α ↪ List Bool} {encS : β ↪ List Bool}
    (A : NPOptimizationProblem encI encS) : Prop :=
  ∃ (L : Language.{0, 0}) (_ : L.IsRelational) (v : Vocabulary L)
    (B : MaxNPFormula.OptimizationProblem v), MaxNP0 B ∧ Nonempty (LReduction A B)

/-- The generating MAX SNP class (`MAX SNP₀`): native optimization problems over relational
structures described by a `MaxNPFormula` whose blocks use no existential first-order witnesses
[Papadimitriou and Yannakakis, §1, pp. 426-427][PapadimitriouYannakakis1991]. -/
def MaxSNP0 {L : Language.{0, 0}} [L.IsRelational] {v : Vocabulary L}
    (A : MaxNPFormula.OptimizationProblem v) : Prop :=
  ∃ φ : MaxNPFormula L, (∀ b ∈ φ.blocks, b.witnesses = 0) ∧ φ.Describes A

/-- MAX SNP is the L-reduction closure of the generating class `MaxSNP0`. -/
def MaxSNP {α β : Type} {encI : α ↪ List Bool} {encS : β ↪ List Bool}
    (A : NPOptimizationProblem encI encS) : Prop :=
  ∃ (L : Language.{0, 0}) (_ : L.IsRelational) (v : Vocabulary L)
    (B : MaxNPFormula.OptimizationProblem v), MaxSNP0 B ∧ Nonempty (LReduction A B)

/-- A generating MAX SNP objective is a generating MAX NP objective. -/
theorem MaxSNP0.maxNP0 {L : Language.{0, 0}} [L.IsRelational] {v : Vocabulary L}
    {A : MaxNPFormula.OptimizationProblem v} (hA : MaxSNP0 A) : MaxNP0 A := by
  obtain ⟨φ, _, hφ⟩ := hA
  exact ⟨φ, hφ⟩

/-- A generating MAX NP problem belongs to MAX NP by the identity reduction. -/
theorem MaxNP0.maxNP {L : Language.{0, 0}} [L.IsRelational] {v : Vocabulary L}
    {A : MaxNPFormula.OptimizationProblem v} (hA : MaxNP0 A) : MaxNP A :=
  ⟨L, inferInstance, v, A, hA, ⟨LReduction.refl A⟩⟩

/-- A problem with an L-reduction to a MAX NP problem is in MAX NP. -/
theorem MaxNP.of_lReduction {α₁ β₁ α₂ β₂ : Type}
    {encI₁ : α₁ ↪ List Bool} {encS₁ : β₁ ↪ List Bool}
    {encI₂ : α₂ ↪ List Bool} {encS₂ : β₂ ↪ List Bool}
    {A : NPOptimizationProblem encI₁ encS₁} {B : NPOptimizationProblem encI₂ encS₂}
    (r : LReduction A B) (hB : MaxNP B) : MaxNP A := by
  obtain ⟨L, hL, v, C, hC, ⟨s⟩⟩ := hB
  exact ⟨L, hL, v, C, hC, ⟨r.trans s⟩⟩

/-- A generating MAX SNP problem belongs to MAX SNP by the identity reduction. -/
theorem MaxSNP0.maxSNP {L : Language.{0, 0}} [L.IsRelational] {v : Vocabulary L}
    {A : MaxNPFormula.OptimizationProblem v} (hA : MaxSNP0 A) : MaxSNP A :=
  ⟨L, inferInstance, v, A, hA, ⟨LReduction.refl A⟩⟩

/-- A problem with an L-reduction to a MAX SNP problem is in MAX SNP. -/
theorem MaxSNP.of_lReduction {α₁ β₁ α₂ β₂ : Type}
    {encI₁ : α₁ ↪ List Bool} {encS₁ : β₁ ↪ List Bool}
    {encI₂ : α₂ ↪ List Bool} {encS₂ : β₂ ↪ List Bool}
    {A : NPOptimizationProblem encI₁ encS₁} {B : NPOptimizationProblem encI₂ encS₂}
    (r : LReduction A B) (hB : MaxSNP B) : MaxSNP A := by
  obtain ⟨L, hL, v, C, hC, ⟨s⟩⟩ := hB
  exact ⟨L, hL, v, C, hC, ⟨r.trans s⟩⟩

/-- Every MAX SNP problem belongs to MAX NP. -/
theorem MaxSNP.maxNP {α β : Type} {encI : α ↪ List Bool} {encS : β ↪ List Bool}
    {A : NPOptimizationProblem encI encS} (hA : MaxSNP A) : MaxNP A := by
  obtain ⟨L, hL, v, B, hB, hred⟩ := hA
  exact ⟨L, hL, v, B, hB.maxNP0, hred⟩

end Cslib.Complexity
