/-
Copyright (c) 2026 Vincent Palma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma
-/

module

import all CslibFrontier.Logics.Propositional.Algebraic.Pigeonhole

/-!
# Enumeration of the algebraic functional pigeonhole axioms

The permutation checks multiplicities for every grid size and coefficient ring.
It uses `import all` to unfold `algPHPPigeonAxioms`, `algPHPHoleAxioms`,
`algPHPFunctionalityAxioms` and their private collision enumerator `collisionAxioms`.
-/

open Cslib.Logic.PL.Algebraic MvPolynomial

example (m n : ℕ) (R : Type*) [CommRing R] :
    let pairs (k : ℕ) := (List.finRange k).flatMap fun i =>
      ((List.finRange k).filter (i < ·)).map (i, ·)
    (algFPHP m n R).Perm (
      (List.finRange m).map (fun i => 1 - ∑ j : Fin n, X (i, j)) ++
      (List.finRange m).flatMap (fun i => (pairs n).map fun p => X (i, p.1) * X (i, p.2)) ++
      (List.finRange n).flatMap (fun j => (pairs m).map fun p => X (p.1, j) * X (p.2, j)) ++
      boolAxioms (Fin m × Fin n) R) := by
  dsimp only
  rw [algFPHP_eq_append_boolAxioms, algFPHPConstraints_eq, algPHPConstraints]
  apply List.Perm.append_right
  simp only [List.append_assoc, List.map_flatMap, List.map_map, Function.comp_def]
  exact List.perm_append_comm.append_left _
