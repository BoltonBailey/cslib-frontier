/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Init
import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.Checker
meta import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.Checker
meta import CslibFrontier.Computability.WordRAM.Structured.FastEval

/-!
# Tests of the word-RAM program for dynamic controllability

Both answers, a network without time-points, a least duration of `0`, and a search that has to wait
for another time-point. Each run is compared with the proved bound on the instructions.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace Cslib.Algorithms.WordRAM.TemporalNetworks.Tests

open Cslib.WordRAM Cslib.Algorithms.TemporalNetworks

/-- A link from `0` to `1` with durations from `x` to `x + 1`, where `0` must come `z` before
`1`. -/
def early (x : ℕ) (z : ℤ) : Instance where
  n := 2
  m := 1
  net :=
    { req := fun i j => if i = 1 ∧ j = 0 then ((-z : ℤ) : WithTop ℤ) else ⊤
      act := fun _ => 0
      tgt := fun _ => 1
      lower := fun _ => x
      upper := fun _ => x + 1 }
  wellFormed :=
    { lower_nonneg := fun _ => by simp
      lower_le_upper := fun _ => by simp
      upper_pos := fun _ => by simp
      tgt_injective := fun _ _ _ => Subsingleton.elim _ _ }

example : (early 1 1).encode = [2, 1, 1, 1, 3, 1, 0, 1, 2, 4] := by decide +kernel

/-- The answer and the number of instructions, without the last one. -/
private meta def answer (w : ℕ) (input : List ℕ) : Option (ℕ × ℕ) :=
  (solver.eval w (200 * (input.headD 0 + 1)) (Data.init input)).map fun (y, steps) =>
    (y.regs Reg.ans, steps)

private meta def check (w : ℕ) (input : List ℕ) (expected : ℕ) : Bool :=
  match answer w input with
  | some (b, steps) => b == expected && steps + 1 ≤ 200 * (input.headD 0 + 1) ^ 3
  | none => false

-- The event may be as early as time `1`, so it may be required to take `1`, but not `2`.
#guard check 8 [2, 1, 1, 1, 3, 1, 0, 1, 2, 4] 1
#guard check 8 [2, 1, 1, 1, 5, 1, 0, 1, 2, 4] 0
-- The same with least duration `0`.
#guard check 8 [2, 1, 1, 1, 0, 1, 0, 1, 0, 2] 1
#guard check 8 [2, 1, 1, 1, 3, 1, 0, 1, 0, 2] 0
-- No time-points.
#guard check 8 [0, 0] 1
-- Three time-points, each at least `1` after the last one: the searches wait for each other.
#guard check 8 [3, 0, 1, 1, 1, 3, 1, 1, 1, 3, 1] 1
-- The same, with the first also at least `1` after the third.
#guard check 8 [3, 0, 1, 1, 3, 3, 1, 1, 1, 3, 1] 0

/-- The theorem applies to the first of these networks, and says what the answer means. -/
example : program.Answers 8 (early 1 1).encode
    ((early 1 1).net.IsDynamicallyControllable .instantaneous) 5400 :=
  program_answers_of_wellFormed _
    ⟨fun _ => by simp [early], (early 1 1).wellFormed.lower_le_upper,
      (early 1 1).wellFormed.tgt_injective⟩ (by decide +kernel)

end Cslib.Algorithms.WordRAM.TemporalNetworks.Tests
