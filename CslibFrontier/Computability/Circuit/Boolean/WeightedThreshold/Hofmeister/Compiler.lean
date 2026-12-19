/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Hofmeister.Compiler.Majority
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Hofmeister.Compiler.Threshold

/-!
# Executable DAG-shared depth-`d` Hofmeister compiler (`THR^d → MAJ^{d+1}`)

Thin public umbrella re-exporting `Hofmeister.Compiler.Threshold` (targeting `Threshold.signature`)
and `Hofmeister.Compiler.Majority` (targeting `Unbounded.extSignature`).

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.compileIntThrDepth`: executable DAG-shared depth-`d`
  Hofmeister compiler targeting unweighted `Threshold.signature`.
* `Cslib.Circuits.Boolean.WeightedThreshold.compileIntThrDepthMajority`: composed compiler
  targeting `Unbounded.extSignature` (`majority`).

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.eval_compileIntThrDepth`,
  `Cslib.Circuits.Boolean.WeightedThreshold.thresholdDepth_compileIntThrDepth_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.depth_compileIntThrDepth_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.size_compileIntThrDepth_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.totalFanIn_compileIntThrDepth_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.computableInPolyTime_compileIntThrDepth`.
* `Cslib.Circuits.Boolean.WeightedThreshold.eval_compileIntThrDepthMajority`,
  `Cslib.Circuits.Boolean.WeightedThreshold.majorityDepth_compileIntThrDepthMajority_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.depth_compileIntThrDepthMajority_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.computableInPolyTime_compileIntThrDepthMajority`.

## References

* [T. Hofmeister, *A Note on the Simulation of Exponential Threshold Weights*, COCOON 1996,
  LNCS 1090, pp. 136–141][Hofmeister1996]
* [M. Goldmann, J. Håstad, A. Razborov, *Majority Gates vs. General Weighted Threshold Gates*,
  Computational Complexity 2(4), 1992, pp. 277–300][GoldmannHastadRazborov1992]
-/
