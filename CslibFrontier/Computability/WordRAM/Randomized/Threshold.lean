/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.Law
public import CslibFrontier.Computability.WordRAM.Randomized.SampleBits
import CslibFrontier.Computability.WordRAM.Randomized.SymbolicExec
import CslibFrontier.Probability.UniformNat

/-!
# Threshold sampling on the randomized word RAM

Compare a uniform word to a threshold to implement exact rational thinning with one random
instruction. The source register holds the denominator minus one.

## Main definitions

* `Cslib.WordRAM.thresholdSample`: structured randomized word-RAM subroutine comparing a uniform
  draw in `[0, regs bound]` against `regs threshold` and writing a Boolean word to `out`.

## Main results

* `Cslib.WordRAM.thresholdSample_law`: `ExecRandLaw` specification giving a 4-instruction,
  1-`rand`-call bound, memory and untouched-register frame preservation, output-bit bound, and the
  exact uniform threshold law.
* `Cslib.WordRAM.thresholdSample_program`: flat compiled program halting in 5 instructions with at
  most 1 `rand` call and exact acceptance probability `regs threshold / (regs bound + 1)`.
-/

public section

namespace Cslib.WordRAM

open Probability
open scoped ENNReal Randomized

variable {B : Basis} {r : ℕ}

/-- Write the Boolean outcome of a uniform draw falling below a threshold.
The random draw overwrites `scratch`. -/
@[expose] def thresholdSample (bound threshold scratch out : Fin r) : Code B r :=
  .seq (.rand scratch bound) (.branch (.lt scratch threshold)
    (.op (.const out 1)) (.op (.const out 0)))

/-- The subroutine takes at most four instructions and one draw, preserves memory and all
registers other than `scratch` and `out`, writes `0` or `1` to `out`, and realizes the threshold
event on a uniform word. -/
theorem thresholdSample_law {w : ℕ} {x : Data r} {bound threshold scratch out : Fin r}
    (hbound : Fits w (x.regs bound)) (hbit : Fits w 1) (hs : scratch ≠ threshold) :
    ExecRandLaw (B := B) w (thresholdSample bound threshold scratch out) x
      (fun y => y.mem = x.mem ∧ y.regs out ≤ 1 ∧
        ∀ j, j ≠ scratch → j ≠ out → y.regs j = x.regs j) 4 1
      (fun y => decide (y.regs out = 1))
      ((PMF.uniformOfFintype (Fin (x.regs bound + 1))).map
        fun k => decide (k.val < x.regs threshold)) := by
  let finish (k : Fin (x.regs bound + 1)) :=
    (x.set scratch k.val).set out (if k.val < x.regs threshold then 1 else 0)
  have he (k : Fin (x.regs bound + 1)) :
      ExecWithin (B := B) w (.branch (.lt scratch threshold)
        (.op (.const out 1)) (.op (.const out 0))) (x.set scratch k.val) (finish k) 3 := by
    by_cases hk : k.val < x.regs threshold
    · simpa only [finish, ite_eq_left hk] using
        (ExecWithin.branch_pos (by grind) (ExecWithin.const hbit)).mono (by decide : 2 ≤ 3)
    · simpa only [finish, ite_eq_right hk] using
        ExecWithin.branch_neg (by grind) (ExecWithin.const (fits_zero w))
  have hP (k : Fin (x.regs bound + 1)) :
      (finish k).mem = x.mem ∧ (finish k).regs out ≤ 1 ∧
        ∀ j, j ≠ scratch → j ≠ out → (finish k).regs j = x.regs j := by
    grind
  refine (ExecRandLaw.rand_seq hbound he hP).congr_law ?_
  congr 1 with k : 1
  grind

/-- As a flat program with a halt instruction, threshold sampling halts within five instructions
and outputs one with probability equal to the threshold divided by the denominator. -/
theorem thresholdSample_program {w : ℕ} {x : Data r} {bound threshold scratch out : Fin r}
    (hbound : Fits w (x.regs bound)) (hbit : Fits w 1) (hs : scratch ≠ threshold)
    (hnum : x.regs threshold ≤ x.regs bound + 1) :
    let p : Program B r := (thresholdSample bound threshold scratch out).program out
    RandHaltsWithin w p ⟨0, x⟩ 5 ∧
      RandCallsBounded w p ⟨0, x⟩ 5 1 ∧
      ((evalRand w p 5 ⟨0, x⟩).map RandCfg.accepts) true =
        (x.regs threshold : ℝ≥0∞) / (x.regs bound + 1 : ℕ) := by
  obtain ⟨hhalt, hcalls, -, hlaw⟩ := (thresholdSample_law (B := B) hbound hbit hs).program out
    (le_refl 5) RandCfg.accepts (fun _ _ => rfl)
  refine ⟨hhalt, hcalls, (congrArg (fun μ : PMF Bool => μ true) hlaw).trans ?_⟩
  rw [uniformFin_decide_lt, min_eq_right hnum]

end Cslib.WordRAM
