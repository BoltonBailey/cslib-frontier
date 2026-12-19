/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.DLOGTIMEUniformNC.Compiler.Circuit
public import CslibFrontier.Computability.Circuit.Boolean.DLOGTIMEUniformNC.Compiler.Depth
public import CslibFrontier.Computability.Circuit.Boolean.DLOGTIMEUniformNC.Compiler.Eval

/-!
# Power-of-2-aligned 4-stage De Morgan compiler for `TCⁱ` and `ACⁱ[q]`

Umbrella barrel re-exporting the 4-stage De Morgan compiler split into three focused submodules:
* `Compiler.Circuit`: extended gate mode (`ExtGateMode`), power-of-2 block geometry (`stagePow`,
  `totalGates`, `mapWirePow`), unified gate generator (`blockGatePow`, `compileGates`),
  well-formedness (`compiledCircuit`, `code_compiledCircuit`), and linear-workspace certificate
  (`blockGatePow_inSpace`).
* `Compiler.Eval`: exact semantic equivalence with `C.eval mode.interp` (`eval_compiledCircuit`).
* `Compiler.Depth`: per-layer multiplicative depth factor (`blockDepth`) and uniform depth bound
  (`depth_compiledCircuit_le`).
-/
