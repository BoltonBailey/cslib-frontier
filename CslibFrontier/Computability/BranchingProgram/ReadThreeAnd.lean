/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.MonoidProgram
public import Mathlib.GroupTheory.Perm.Basic

/-!
# A read-three program for four-bit AND on six states

Cook and Mertz [CookMertz2022, §5] report that a search did not find a
permutation program for four-bit AND using three reads per bit. Here an
explicit witness uses the same order in all three scans. Its true action is
a product of two disjoint three-cycles, so no initial state is fixed.

This original witness was found by finite search. The certificate checks its action
directly in the monoid program model. It has length twelve, so the gain over
a read-four program at this input size is in maximum reads per variable.
-/

namespace Cslib.BranchingPrograms

open Equiv

private def target : Perm (Fin 6) :=
  swap 0 5 * swap 5 4 * swap 1 2 * swap 2 3

private def six : MonoidProgram (Fin 4) Bool (Perm (Fin 6)) :=
  let a : Perm (Fin 6) := swap 0 1 * swap 2 4 * swap 3 5
  let b : Perm (Fin 6) := swap 0 1 * swap 1 4 * swap 2 3 * swap 3 5
  let c : Perm (Fin 6) := swap 1 4 * swap 4 5 * swap 5 2
  let d : Perm (Fin 6) := swap 0 3 * swap 3 5 * swap 5 4
  let e : Perm (Fin 6) := swap 0 1 * swap 2 5 * swap 3 4
  let f : Perm (Fin 6) := swap 0 2 * swap 2 4 * swap 4 3 * swap 3 1
  let read (i : Fin 4) (g : Perm (Fin 6)) := Instruction.cond i g 1
  FreeMonoid.ofList
    [read 0 a, read 1 d, read 2 d, read 3 e,
     read 0 b, read 1 b, read 2 a, read 3 c,
     read 0 c, read 1 e, read 2 f, read 3 f]

-- Check the four bits as separate arguments to avoid enumerating functions.
private theorem checkSix : ∀ (a b c d : Bool) (i : Fin 6),
    six.eval (fun j ↦ if j = 0 then a else if j = 1 then b else if j = 2 then c else d) i =
    (if a && b && c && d then target else 1) i := by
  decide +kernel

/-- A permutation program on six states computes four-bit AND with three
ordered passes. The exact schedule counts every instruction. The true
action moves all six states. -/
public theorem exists_readThree_and_four :
    ∃ (P : MonoidProgram (Fin 4) Bool (Perm (Fin 6))) (σ : Perm (Fin 6)),
      P.toList.map Instruction.var = [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3] ∧
      (∀ s, σ s ≠ s) ∧ P.Computes σ (fun x ↦ x 0 && x 1 && x 2 && x 3) := by
  refine ⟨six, target, rfl, by decide +kernel, fun x => Perm.ext fun i => ?_⟩
  have hx : (fun j : Fin 4 ↦ if j = 0 then x 0 else if j = 1 then x 1 else
      if j = 2 then x 2 else x 3) = x :=
    funext fun j => by fin_cases j <;> rfl
  simpa only [hx] using checkSix (x 0) (x 1) (x 2) (x 3) i

end Cslib.BranchingPrograms
