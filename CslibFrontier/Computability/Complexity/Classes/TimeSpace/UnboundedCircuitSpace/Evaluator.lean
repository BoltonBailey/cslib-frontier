/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module  -- shake: keep-all
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace.Evaluator.UnboundedXor
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.UnboundedCircuitSpace.Evaluator.DeMorgan

/-!
# `O(√(g log g) + log |enc|)`-space evaluation of unbounded-fan-in `{NOT, AND, OR, XOR}` circuits

Umbrella module re-exporting the `O(√(g log g) + log |enc|)`-space and `DSPACE(√(L log L))`
circuit-evaluation theorems following [SibgatullinWilliams2026] and [Shalunov2025]:

* `UnboundedCircuitSpace.Evaluator.UnboundedXor`: native `MultiTapeTM` evaluation for arbitrary
  unbounded-fan-in `{NOT, AND, OR, XOR}` circuits (`computableInSpace_eval_unboundedXorCircuit`,
  `unboundedXorCircuitValue_mem_DSPACE_sqrt`), built over the leaf and gate-vector query-machine
  subroutines in `Evaluator.Subroutines`.
* `UnboundedCircuitSpace.Evaluator.DeMorgan`: fan-in-2 De Morgan embedding
  (`embedDeMorganInstance`) and `CircuitValue` corollaries (`computableInSpace_eval_circuitValue`,
  `circuitValue_mem_DSPACE_sqrt`).

## References

* [D. Sibgatullin and R. Williams, *Space-Efficient Simulations Beyond Multitape Turing Machines*,
  ECCC TR26-223, 2026][SibgatullinWilliams2026]
* [Y. Shalunov, *Improved Bounds on the Space Complexity of Circuit Evaluation*,
  arXiv:2504.20950, 2025][Shalunov2025]
-/
