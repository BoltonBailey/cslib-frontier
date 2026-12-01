/-
Copyright (c) 2026 Vincent Palma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.CNF.PCR
public import CslibFrontier.Logics.Propositional.Algebraic.Pigeonhole

/-!
# Algebraic functional PHP on PCR literal coordinates

`algFPHPWithTwins` places the algebraic pigeon, functionality and hole equations in the
positive literal coordinates. The PCR axioms make the two coordinates complementary
idempotents. On a Boolean assignment, a positive coordinate equal to one means that the
pigeon occupies the hole.
-/

public section

namespace Cslib.Logic.PL.Algebraic

/-- The algebraic functional pigeonhole constraints on the positive coordinates, followed by
the complementarity and Boolean axioms on the twin-variable grid. -/
@[expose] noncomputable def algFPHPWithTwins (m n : ℕ) (R : Type*) [CommRing R] :
    List (MvPolynomial (Literal (Fin m × Fin n)) R) :=
  (algFPHPConstraints m n R).map (MvPolynomial.rename fun v => (v, true)) ++
    PCR.axioms (Fin m × Fin n) R

/-- At complementary Boolean coordinates, the twin system vanishes exactly on the
Boolean solutions of the original algebraic functional pigeonhole system. -/
theorem eval_algFPHPWithTwins_eq_zero_iff {m n : ℕ} {R : Type*} [CommRing R]
    (x : Fin m × Fin n → Bool) :
    (∀ p ∈ algFPHPWithTwins m n R, MvPolynomial.eval (Literal.toPolyAssignment R x) p = 0) ↔
      IsBoolSolution (algFPHP m n R) x := by
  have hpos : (Literal.toPolyAssignment R x) ∘ (fun v => (v, true)) =
      Cslib.BitString.bitPoint x := by
    funext v
    cases h : x v <;> simp [Cslib.BitString.bitPoint, h]
  rw [isBoolSolution_algFPHP_iff_constraints]
  simp only [algFPHPWithTwins, IsBoolSolution, List.mem_append, List.mem_map, or_imp, forall_and,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, MvPolynomial.eval_rename, hpos,
    and_iff_left_iff_imp]
  exact fun _ _ hp => PCR.eval_eq_zero_of_mem_axioms x hp

end Cslib.Logic.PL.Algebraic
