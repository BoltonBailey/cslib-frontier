/-
Copyright (c) 2026 Vincent Palma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.FunctionalPigeonhole.PCR
public import CslibFrontier.Logics.Propositional.Pigeonhole.Variants

/-!
# Input axioms of the two functional pigeonhole systems

On PCR literal coordinates, the CNF presentation contributes the product of the negative
coordinates in each row. The algebraic presentation contributes one minus the sum of the
positive coordinates in each row. Both inputs contain the same row and column collision
polynomials and the same PCR axioms. This comparison holds over any commutative ring,
including when either side of the grid is empty.

## Main results

* `mem_functionalPigeonhole_toPCRPolys_iff` characterizes the squarefree CNF inputs.
* `mem_algFPHPWithTwins_iff` characterizes the algebraic inputs on the same coordinates.
-/

public section

namespace Cslib.Logic.PL.Algebraic

open MvPolynomial

/-- A collision in one row or column, indexed in increasing order, or a PCR axiom
for the literal coordinates of the grid. -/
@[expose] def IsFPHPSharedAxiom (m n : ℕ) (R : Type*) [CommRing R]
    (p : MvPolynomial (Literal (Fin m × Fin n)) R) : Prop :=
  (∃ (i : Fin m) (j k : Fin n), j < k ∧ p = X ((i, j), true) * X ((i, k), true)) ∨
  (∃ (i k : Fin m) (j : Fin n), i < k ∧ p = X ((i, j), true) * X ((k, j), true)) ∨
  p ∈ PCR.axioms (Fin m × Fin n) R

variable {m n : ℕ} {R : Type*} [CommRing R]
variable {p : MvPolynomial (Literal (Fin m × Fin n)) R}

/-- Functionality gives a shared collision polynomial in either order of the two holes. -/
theorem IsFPHPSharedAxiom.rowCollision (i : Fin m) {j k : Fin n} (h : j ≠ k) :
    IsFPHPSharedAxiom m n R (X ((i, j), true) * X ((i, k), true)) := by
  rcases lt_or_gt_of_ne h with hjk | hkj
  · exact .inl ⟨i, j, k, hjk, rfl⟩
  · exact .inl ⟨i, k, j, hkj, mul_comm _ _⟩

/-- Every cell's complementarity equation is shared by the two presentations. -/
theorem IsFPHPSharedAxiom.complement (v : Fin m × Fin n) :
    IsFPHPSharedAxiom m n R (PCR.complementAxiom v) :=
  .inr (.inr (PCR.complementAxiom_mem_axioms v))

/-- The squarefree PCR polynomial of the pigeon clause of row `i` is the product of the twin
variables of the false literals of its cells. -/
theorem toPCRPoly_pigeonClause (i : Fin m) :
    (CNF.pigeonClause n i).toPCRPoly R = ∏ j : Fin n, X ((i, j), false) := by
  rw [Clause.toPCRPoly_eq_prod, CNF.pigeonClause, List.toFinset_map, List.toFinset_finRange,
    Finset.prod_image]
  · simp only [Std.Internal.Sat.Literal.negate, Bool.not_true]
  · intro j _ k _ h
    simpa using h

/-- The squarefree PCR polynomial of a clause of two distinct negative literals is the product of
the twin variables of the two complementary (positive) literals. -/
theorem toPCRPoly_negative_pair {V : Type*} [DecidableEq V] {u v : V} (h : u ≠ v) :
    Clause.toPCRPoly [(u, false), (v, false)] R = X (u, true) * X (v, true) := by
  rw [Clause.toPCRPoly_cons_of_not_mem (by simp [h]),
    Clause.toPCRPoly_cons_of_not_mem (by simp), Clause.toPCRPoly_nil, mul_one]
  simp only [Std.Internal.Sat.Literal.negate, Bool.not_false]

/-- The squarefree PCR inputs are the negative row products and the shared axioms. -/
theorem mem_functionalPigeonhole_toPCRPolys_iff :
    p ∈ (CNF.functionalPigeonhole m n).toPCRPolys R ↔
      (∃ i : Fin m, p = ∏ j : Fin n, X ((i, j), false)) ∨ IsFPHPSharedAxiom m n R p := by
  rw [CNF.toPCRPolys, List.mem_append, IsFPHPSharedAxiom, ← or_assoc, ← or_assoc]
  refine or_congr ?_ Iff.rfl
  rw [or_assoc, List.mem_map]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rcases CNF.mem_functionalPigeonhole.1 hc with ⟨i, rfl⟩ | ⟨i, j, k, h, rfl⟩ |
      ⟨i, k, j, h, rfl⟩
    · exact .inl ⟨i, toPCRPoly_pigeonClause i⟩
    · exact .inr (.inl ⟨i, j, k, h, toPCRPoly_negative_pair (by simp [h.ne])⟩)
    · exact .inr (.inr ⟨i, k, j, h, toPCRPoly_negative_pair (by simp [h.ne])⟩)
  · rintro (⟨i, rfl⟩ | ⟨i, j, k, h, rfl⟩ | ⟨i, k, j, h, rfl⟩)
    · exact ⟨_, CNF.mem_functionalPigeonhole.2 (.inl ⟨i, rfl⟩), toPCRPoly_pigeonClause i⟩
    · exact ⟨_, CNF.mem_functionalPigeonhole.2 (.inr (.inl ⟨i, j, k, h, rfl⟩)),
        toPCRPoly_negative_pair (by simp [h.ne])⟩
    · exact ⟨_, CNF.mem_functionalPigeonhole.2 (.inr (.inr ⟨i, k, j, h, rfl⟩)),
        toPCRPoly_negative_pair (by simp [h.ne])⟩

/-- The algebraic inputs on literal coordinates are the linear pigeon equations and
the shared axioms. -/
theorem mem_algFPHPWithTwins_iff :
    p ∈ algFPHPWithTwins m n R ↔
      (∃ i : Fin m, p = sumEqOnePoly Finset.univ (fun j : Fin n => ((i, j), true))) ∨
        IsFPHPSharedAxiom m n R p := by
  rw [algFPHPWithTwins, PC.mem_toPCRSystem, IsFPHPSharedAxiom, ← or_assoc, ← or_assoc]
  refine or_congr ?_ Iff.rfl
  rw [or_assoc]
  constructor
  · rintro ⟨q, hq, rfl⟩
    rcases mem_algFPHPConstraints.1 hq with ⟨i, rfl⟩ | ⟨i, j, k, h, rfl⟩ | ⟨i, k, j, h, rfl⟩
    · exact .inl ⟨i, by simp [algPHPPigeonPoly]⟩
    · exact .inr (.inl ⟨i, j, k, h, by simp⟩)
    · exact .inr (.inr ⟨i, k, j, h, by simp⟩)
  · rintro (⟨i, rfl⟩ | ⟨i, j, k, h, rfl⟩ | ⟨i, k, j, h, rfl⟩)
    · exact ⟨_, mem_algFPHPConstraints.2 (.inl ⟨i, rfl⟩), by simp [algPHPPigeonPoly]⟩
    · exact ⟨_, mem_algFPHPConstraints.2 (.inr (.inl ⟨i, j, k, h, rfl⟩)), by simp⟩
    · exact ⟨_, mem_algFPHPConstraints.2 (.inr (.inr ⟨i, k, j, h, rfl⟩)), by simp⟩

end Cslib.Logic.PL.Algebraic
