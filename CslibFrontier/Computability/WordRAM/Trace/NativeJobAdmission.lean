/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.NativeJobMass

/-!
# Admission before issuing jobs

A deterministic test leaves a verdict and a zero register. The zero branch skips
the job program and halts immediately. The other branch can issue commands and
make random choices.

## Main definitions

* `admission` places the branch and rejection halt around a job program.

## Main results

* `jobMass.admission` gives the weight from the start of the test, charging
  the actual time taken by the test and the branch.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.BinaryChoice

open Jobs

variable {B : Basis} {r : ℕ}

/-- Place the job program immediately after the test and branch. A zero verdict
jumps over the entire program to a halt returning zero. -/
def admission (test : Code B r) (ok zero : Fin r) (pc : ℕ)
    (body : List (Instruction B r)) : List (Instruction B r) :=
  ((test.assemble pc).map Instruction.native) ++
    (.native (.branch (.eq ok zero) (pc + test.size + 1 + body.length)) ::
      (body ++ [.native (.halt zero)]))

/-- The body starts after the fixed test and one branch instruction. -/
theorem admission_length (test : Code B r) (ok zero : Fin r) (pc : ℕ)
    (body : List (Instruction B r)) :
    (admission test ok zero pc body).length = test.size + 1 + body.length + 1 := by
  simp only [admission, List.length_append, List.length_map, Code.length_assemble,
    List.length_cons, List.length_nil]
  omega

/-- The admitted computation can use the placement of its own instructions
without opening the assembled test. -/
theorem admission_contains_body {test : Code B r} {ok zero : Fin r} {pc : ℕ}
    {program body : List (Instruction B r)}
    (placed : Cslib.Program.Contains program pc (admission test ok zero pc body)) :
    Cslib.Program.Contains program (pc + test.size + 1) body := by
  unfold admission at placed
  have tail := placed.append_right
  rw [List.length_map, Code.length_assemble] at tail
  exact tail.cons_tail.append_left

/-- The rejected path has no commands. A nonzero verdict leaves the entire remaining
budget for the job program, starting in the state returned by the test. -/
theorem jobMass.admission {M : Type*} [AddMonoid M] {w pc t fuel : ℕ}
    {test : Code B r} {ok zero : Fin r} {program body : List (Instruction B r)}
    {x y : Data r} (f : Option (JobPath r) → M)
    (placed : Cslib.Program.Contains program pc (BinaryChoice.admission test ok zero pc body))
    (run : Exec w test x y t) (hz : y.regs zero = 0) (clock : t + 2 ≤ fuel) :
    jobMass w program f fuel pc x =
      if y.regs ok = 0 then f (some ⟨.halt 0, []⟩)
      else jobMass w program f (fuel - (t + 1)) (pc + test.size + 1) y := by
  unfold BinaryChoice.admission at placed
  have tail := placed.append_right
  rw [List.length_map, Code.length_assemble] at tail
  have path := (Emission.assemble run placed.append_left).seq
    (Emission.branch y (.eq ok zero) tail.head)
  have split : fuel = fuel - (t + 1) + (t + 1) := by omega
  conv => lhs; rw [split, jobMass.of_emission f _ path]
  simp only [Cond.Holds, hz]
  split
  · rw [show fuel - (t + 1) = fuel - (t + 2) + 1 by omega,
      jobMass.halt f y _ tail.cons_tail.append_right.head, hz]
  · rfl

end Cslib.WordRAM.RegisterTrace.BinaryChoice
