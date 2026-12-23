/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Layered.Compile
public import CslibFrontier.Computability.Circuit.Boolean.Layered.PolyTime
public import CslibFrontier.Computability.Circuit.Boolean.DepthTime.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime

import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time compilation into consecutive layers

The certificates follow the actual raw compiler: compute the depth table and selected-output
maximum, then generate both microlevels at each depth. The input count and internal enumeration
counters are unary; source wire references and emitted node references are binary. Every layer,
node, delimiter and output selector is included in the output encoding.

The construction is uniform in the input count, gate count and number of designated outputs.
It is polynomial-time on all raw code, without a well-formedness or promised-depth hypothesis.

## Main results

* `Cslib.Circuits.Boolean.Layered.computableInPolyTime_prepareLayer`,
  `computableInPolyTime_finishLayer`: generate the two microlevels of a depth.
* `Cslib.Circuits.Boolean.Layered.computableInPolyTime_schedule`: generate all levels.
* `Cslib.Circuits.Boolean.Layered.computableInPolyTime_compile`: compute depths and emit
  the complete schedule and output selectors.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 6.1][AroraBarak09]
-/

public section

namespace Cslib.Circuits.Boolean.Layered

open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

/-- Decide whether a unary-numbered wire is already available, then emit its binary copy index. -/
@[fun_prop]
theorem computableInPolyTime_carry {depths : α → List ℕ} {level wire : α → ℕ}
    (hdepths : ComputableInPolyTime depths input (encList encUnary))
    (hlevel : ComputableInPolyTime level input encUnary)
    (hwire : ComputableInPolyTime wire input encUnary) :
    ComputableInPolyTime (fun a => carry (depths a) (level a) (wire a)) input encNode := by
  have := computableInPolyTime_nodeCopy
  polytime [carry]

/-- Prepare the first intermediate, retaining binary source references. -/
@[fun_prop]
theorem computableInPolyTime_prepareFirst {gate : α → Op × List ℕ}
    (hgate : ComputableInPolyTime gate input encGate) :
    ComputableInPolyTime (fun a => prepareFirst (gate a)) input encNode := by
  have := computableInPolyTime_nodeNand
  apply finite_cases (branch := fun op a => prepareFirst (op, (gate a).2)) hgate.fst'
  intro op
  cases op <;> polytime [prepareFirst]

/-- Prepare the second intermediate, retaining the binary source reference. -/
@[fun_prop]
theorem computableInPolyTime_prepareSecond {gate : α → Op × List ℕ}
    (hgate : ComputableInPolyTime gate input encGate) :
    ComputableInPolyTime (fun a => prepareSecond (gate a)) input encNode := by
  have := computableInPolyTime_nodeNand
  apply finite_cases (branch := fun op a => prepareSecond (op, (gate a).2)) hgate.fst'
  intro op
  cases op <;> polytime [prepareSecond]

/-- Finish a gate, computing scratch positions in unary before emitting binary indices. -/
@[fun_prop]
theorem computableInPolyTime_finish {inputCount gateCount gateIndex : α → ℕ}
    {op : α → Op} (hn : ComputableInPolyTime inputCount input encUnary)
    (hg : ComputableInPolyTime gateCount input encUnary)
    (hj : ComputableInPolyTime gateIndex input encUnary)
    (hop : ComputableInPolyTime op input encOp) :
    ComputableInPolyTime
      (fun a => finish (inputCount a) (gateCount a) (gateIndex a) (op a)) input encNode := by
  have := computableInPolyTime_nodeCopy
  have := computableInPolyTime_nodeNand
  apply finite_cases
    (branch := fun op a => finish (inputCount a) (gateCount a) (gateIndex a) op) hop
  intro op
  cases op with
  | const _ | not =>
    change ComputableInPolyTime
      (fun a => .copy (inputCount a + gateCount a + gateIndex a)) input encNode
    polytime
  | and =>
    change ComputableInPolyTime
      (fun a => .nand (inputCount a + gateCount a + gateIndex a)
        (inputCount a + gateCount a + gateIndex a)) input encNode
    polytime
  | or =>
    change ComputableInPolyTime
      (fun a => .nand (inputCount a + gateCount a + gateIndex a)
        (inputCount a + 2 * gateCount a + gateIndex a)) input encNode
    polytime

/-- Generate a preparation layer, charging the complete framed node list. -/
@[fun_prop]
theorem computableInPolyTime_prepareLayer {inputCount level : α → ℕ}
    {gates : α → List (Op × List ℕ)} {depths : α → List ℕ}
    (hn : ComputableInPolyTime inputCount input encUnary)
    (hgates : ComputableInPolyTime gates input (encList encGate))
    (hdepths : ComputableInPolyTime depths input (encList encUnary))
    (hlevel : ComputableInPolyTime level input encUnary) :
    ComputableInPolyTime
      (fun a => prepareLayer (inputCount a) (gates a) (depths a) (level a))
      input (encList encNode) := by
  polytime [prepareLayer]

/-- Generate a finishing layer, including copies and all cleared scratch slots. -/
@[fun_prop]
theorem computableInPolyTime_finishLayer {inputCount level : α → ℕ}
    {gates : α → List (Op × List ℕ)} {depths : α → List ℕ}
    (hn : ComputableInPolyTime inputCount input encUnary)
    (hgates : ComputableInPolyTime gates input (encList encGate))
    (hdepths : ComputableInPolyTime depths input (encList encUnary))
    (hlevel : ComputableInPolyTime level input encUnary) :
    ComputableInPolyTime
      (fun a => finishLayer (inputCount a) (gates a) (depths a) (level a))
      input (encList encNode) := by
  have := computableInPolyTime_nodeCopy
  polytime [finishLayer]

/-- Generate both microlevels at every computed unary depth, charging their full encoding. -/
@[fun_prop]
theorem computableInPolyTime_schedule {inputCount depth : α → ℕ}
    {gates : α → List (Op × List ℕ)} {depths : α → List ℕ}
    (hn : ComputableInPolyTime inputCount input encUnary)
    (hgates : ComputableInPolyTime gates input (encList encGate))
    (hdepths : ComputableInPolyTime depths input (encList encUnary))
    (hdepth : ComputableInPolyTime depth input encUnary) :
    ComputableInPolyTime
      (fun a => schedule (inputCount a) (gates a) (depths a) (depth a))
      input (encList (encList encNode)) := by
  fun_prop [schedule]

/-- Compile arbitrary raw code in native polynomial time. The input count is unary; all source
references and output selectors are binary. Depth computation and the entire emitted schedule
are included, with no validity premise or fixed input/output arity. -/
@[fun_prop]
theorem computableInPolyTime_compile {inputCount : α → ℕ}
    {code : α → List (Op × List ℕ) × List ℕ}
    (hn : ComputableInPolyTime inputCount input encUnary)
    (hcode : ComputableInPolyTime code input encCode) :
    ComputableInPolyTime (fun a => compile (inputCount a) (code a)) input encCompiled := by
  polytime [compile]

end Cslib.Circuits.Boolean.Layered
