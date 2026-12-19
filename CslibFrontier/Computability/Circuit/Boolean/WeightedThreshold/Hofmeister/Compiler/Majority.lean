/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.IntThreshold
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Hofmeister.Compiler.Threshold
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Hofmeister.Encoding
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic

/-!
# Composed `Unbounded.extSignature` (`majority`) Hofmeister compiler

Composes `compileIntThrDepth` with `thresholdToMajoritySigma` to target `Unbounded.extSignature`.

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.compileIntThrDepthMajority`: composed compiler
  targeting `Unbounded.extSignature` (`majority`).

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.eval_compileIntThrDepthMajority`,
  `Cslib.Circuits.Boolean.WeightedThreshold.majorityDepth_compileIntThrDepthMajority_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.depth_compileIntThrDepthMajority_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.computableInPolyTime_compileIntThrDepthMajority`:
  exactness, depth bounds, and native `MultiTapeTM` polynomial-time computability.
-/

public section

namespace Cslib.Circuits.Boolean.WeightedThreshold

open Turing.MultiTapeTM

/-- Lowered `Unbounded.extSignature` (`majority`) Hofmeister compiler of `majorityCost`-depth
`≤ d + 1`. -/
@[expose] def compileIntThrDepthMajority (d : ℕ) (c : Σ n, Circuit IntThreshold.signature n 1) :
    Σ n, Circuit Unbounded.extSignature n 1 :=
  thresholdToMajoritySigma (compileIntThrDepth d c)

/-- Exact semantic correctness of `compileIntThrDepthMajority d` on all circuits of depth `≤ d`. -/
theorem eval_compileIntThrDepthMajority {d : ℕ} (c : Σ n, Circuit IntThreshold.signature n 1)
    (hd : c.snd.depth ≤ d) :
    (compileIntThrDepthMajority d c).snd.eval (Unbounded.extInterpretation majority) =
      c.snd.eval IntThreshold.interpretation :=
  (eval_thresholdToMajoritySigma (compileIntThrDepth d c)).trans (eval_compileIntThrDepth c hd)

/-- `compileIntThrDepthMajority d` achieves `majorityCost`-depth at most `d + 1`. -/
theorem majorityDepth_compileIntThrDepthMajority_le (d : ℕ)
    (c : Σ n, Circuit IntThreshold.signature n 1) :
    (compileIntThrDepthMajority d c).snd.depthWith majorityCost ≤ d + 1 :=
  (majorityDepth_thresholdToMajoritySigma_le (compileIntThrDepth d c)).trans
    (thresholdDepth_compileIntThrDepth_le d c)

/-- `compileIntThrDepthMajority d` achieves raw depth at most `2 * (d + 2)`. -/
theorem depth_compileIntThrDepthMajority_le (d : ℕ)
    (c : Σ n, Circuit IntThreshold.signature n 1) :
    (compileIntThrDepthMajority d c).snd.depth ≤ 2 * (d + 2) :=
  (depth_thresholdToMajoritySigma_le (compileIntThrDepth d c)).trans
    (Nat.mul_le_mul_left 2 (depth_compileIntThrDepth_le d c))

/-- Native `MultiTapeTM` polynomial-time Hofmeister compiler directly into
`Unbounded.encExtCircuit 1`. -/
theorem computableInPolyTime_compileIntThrDepthMajority (d : ℕ) :
    ComputableInPolyTime (compileIntThrDepthMajority d)
      (encIntThresholdCircuit 1) (Unbounded.encExtCircuit 1) :=
  computableInPolyTime_thresholdToMajoritySigma.comp (computableInPolyTime_compileIntThrDepth d)

end Cslib.Circuits.Boolean.WeightedThreshold
