/-
Copyright (c) 2026 Erik Demaine, Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Daniel M. Borkhus
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.PCP.WrappedDeBruijn
meta import CslibFrontier.Computability.PCP.WrappedDeBruijnColoring
meta import CslibFrontier.Computability.PCP.WrappedDeBruijnCopyChainPlacement
meta import CslibFrontier.Computability.PCP.WrappedDeBruijnVertexTerms

/-!
# Wrapped de Bruijn PCP tests

Boundary checks for wrapped de Bruijn clock selection, vertex packing, affine shifts,
vertex-term evaluation, and hoisted copy-chain encoded clause compilation.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PCPWrappedDeBruijn

open Cslib Cslib.BinaryField Cslib.PCP

/-! ### Clock selection, vertex packing, and affine shifts -/

-- A zero request uses two layers, and three requested layers round up to four.
set_option linter.hashCommand false in
#guard wrappedDeBruijnClockCode 0 == 3 && wrappedDeBruijnClockCode 3 == 7

-- A four-vertex packed domain needs a degree-three target, even at a power-of-two count.
set_option linter.hashCommand false in
#guard wrappedDeBruijnTargetCode 0 == 0 && wrappedDeBruijnTargetCode 4 == 11

-- The verifier threshold is 200 here, so the next field has 256 elements.
set_option linter.hashCommand false in
#guard wrappedDeBruijnVerifierFieldCode 1 1 2 == 283 &&
  wrappedDeBruijnVerifierFieldCode 1 1 1 == 0

-- The coefficient word drops the degree-eight bit of code 283 and retains its low bit.
set_option linter.hashCommand false in
#guard wrappedDeBruijnVerifierModulusTail 1 1 2 ==
    [true, true, false, true, true, false, false, false] &&
  wrappedDeBruijnVerifierModulusTail 1 1 1 == []

-- In the four-layer clock, X² reduces to X + 1. The same payload follows both layer words.
set_option linter.hashCommand false in
#guard wrappedDeBruijnVertexWord [true, true] 0 [false, true] == [false, false, false, true] &&
  wrappedDeBruijnVertexWord [true, true] 3 [false, true] == [true, true, false, true]

-- The prefix selects the last layer regardless of the payload. A short prefix cannot match.
set_option linter.hashCommand false in
#guard wrappedDeBruijnLayerIndex? [true, true] 3 [true, true, false, true] == some 3 &&
  wrappedDeBruijnLayerIndex? [true, true] 3 [true] == none

-- Layer three and payload two select the third entry in the fourth row. Short rows reject.
set_option linter.hashCommand false in
#guard wrappedDeBruijnConstraint? [[], [], [], [4, 7, 9]] [true, true] 3
    [true, true, false, true] == some 9 &&
  wrappedDeBruijnConstraint? [[], [], [], [4, 7]] [true, true] 3
    [true, true, false, true] == none

-- Tabulation preserves the layer and payload orders and gives one column at width zero.
set_option linter.hashCommand false in
#guard wrappedDeBruijnConstraint?
    (wrappedDeBruijnConstraintTable 4 2 fun layer word =>
      10 * layer + (if word[1]? == some true then 2 else 1))
    [true, true] 3 [true, true, false, true] == some 32 &&
  wrappedDeBruijnConstraintTable 2 0 (fun layer word => layer + word.length) == [[0], [1]]

-- The second bit alone selects the modulus. All four bits exercise the two cancellations.
set_option linter.hashCommand false in
#guard wrappedDeBruijnShiftWord [true, true] 2 [false, true, false, false] ==
    [true, true, true, false, false, false] &&
  wrappedDeBruijnShiftWord [true, true] 2 [true, true, true, true] ==
  [false, true, false, false, false, true]

-- The high layer and last payload bits differ on both the interior and wrap transitions.
set_option linter.hashCommand false in
#guard wrappedDeBruijnCorrectionBits 2 3 2 [false, true, true, false] true ==
    [false, true, true, false] &&
  wrappedDeBruijnCorrectionBits 2 3 3 [true, true, false, false] true ==
    [true, true, true, false]

-- The zero and one successors use different slots, including on the wrap to layer zero.
set_option linter.hashCommand false in
#guard List.ofFn (wrappedDeBruijnLocalQueryIndices 2 3 2 [false, true, true, false]) == [0, 4, 8] &&
  List.ofFn (wrappedDeBruijnLocalQueryIndices 2 3 3 [true, true, false, true]) == [0, 17, 13]

-- The packed successor agrees on an ordinary transition and on the transition to layer zero.
set_option linter.hashCommand false in
#guard wrappedDeBruijnNeighborWord [true, true] 3 2 [false, true, true, false] true ==
    [true, true, true, true] &&
  wrappedDeBruijnNeighborWord [true, true] 3 3 [true, true, false, true] false ==
    [false, false, true, false]

/-! ### Vertex terms over GF(4) on both layers of the two-layer clock -/

meta def vertexAccepts (layer : ℕ) (payload : List Bool) (colors : Fin 3 → ℕ) : Bool :=
  !(layer == 1 && payload == [true] && colors 1 == 1 && colors 2 == 0)

meta def evalVertexSlice (layer : ℕ) (bit : Bool) (oneSlot : ℕ) : List Bool :=
  let packed := wrappedDeBruijnVertexWord [true] layer [bit]
  let terms := wrappedDeBruijnVertexTerms [true] [true, true] 1 [[], [true]] packed vertexAccepts
  evalPolynomialWords (powerMulTable [true, true, true]) terms
    ((List.range 18).map fun i => if i == oneSlot then [true] else [])

-- At layer one and payload one, slots 17 and 13 hold the zero and one successors.
set_option linter.hashCommand false in
#guard evalVertexSlice 1 true 17 == [true, false] && evalVertexSlice 1 true 13 == [false, false]

-- With the same colors in successor order, changing either the layer or payload accepts.
set_option linter.hashCommand false in
#guard evalVertexSlice 0 true 15 == [false, false] && evalVertexSlice 1 false 5 == [false, false]

/-! ### `WrappedDeBruijnVertex` named fields, computable `DecidableEq`, and `Fintype.card` -/

-- Named `.word` and `.layer` fields, successor/walk transitions, computable `DecidableEq`,
-- and `Fintype.card` all reduce across the `module` boundary.
example :
    let v : WrappedDeBruijnVertex 1 2 := { word := ![1, 0], layer := 2 }
    let s0 := wrappedDeBruijnSuccessor 0 v
    let s1 := wrappedDeBruijnSuccessor 1 v
    let w := wrappedDeBruijnWalk v ![1, 0]
    s0.word = ![0, 1] ∧ s0.layer = 0 ∧ s1.word = ![1, 1] ∧ s1.layer = 0 ∧
    w = { word := ![1, 1], layer := 1 } ∧ s0 ≠ s1 ∧ w ≠ { word := ![1, 1], layer := 0 } ∧
    Fintype.card (WrappedDeBruijnVertex 1 2) = 12 := by
  decide

/-! ### Hoisted route-layer precomputation and copy-chain encoded clause compilation -/

-- Precomputed per-stage routed source layers match `wrappedDeBruijnTableWire` on occupied stages,
-- unassigned words, and the segment-endpoint boundary, and return an empty array at zero steps.
set_option linter.hashCommand false in
#guard
  let rows := [[2, 3, 0, 1]]
  let sources := [[false, false]]
  let layers := wrappedDeBruijnTableRouteLayers rows sources 2
  layers == #[[[false, false]], [[true, false]]] &&
    wrappedDeBruijnTableRouteLayers rows sources 0 == #[] &&
    (List.range 3).all fun stage =>
      [[false, false], [true, false], [false, true]].all fun word =>
        wrappedDeBruijnTableLayerWire rows layers 2 stage word ==
          wrappedDeBruijnTableWire ⟨rows, sources, 2, stage, word⟩

-- Compiling a 1-gate AND circuit at `depth = 1` (6 return wires, 3 copy-chain gates, 1 output)
-- and at its full routing clock `depth = 26` (`(3 + 2)^2 + 1`) exercises both `steps = 0` and
-- `0 < steps` hoisted routing tables; reverting hoisting causes both checks to hang.
set_option linter.hashCommand false in
#guard
  let cls1 := wrappedDeBruijnCopyChainEncodedClauses ⟨1, [(.and, [0, 0])], 0, 1⟩
  let cls26 := wrappedDeBruijnCopyChainEncodedClauses ⟨1, [(.and, [0, 0])], 0, 26⟩
  let cls4 := wrappedDeBruijnCopyChainEncodedClauses
    ⟨2, [(.and, [0, 1]), (.or, [0, 2]), (.not, [1]), (.and, [2, 4])], 0, 1⟩
  let layerCount (cls : List WrappedDeBruijnEncodedClause) (l : ℕ) :=
    (cls.filter fun c => c.anchorLayer == l).length
  cls1.length == 40 &&
    cls1.all (fun c => c.anchorWord.length == 5 && c.anchorLayer ≤ 1) &&
    layerCount cls1 0 == 24 && layerCount cls1 1 == 16 &&
    (cls1.drop 36).all (fun c =>
      c.anchorWord == List.replicate 5 false && c.anchorLayer == 1 && c.polarity 0 == true) &&
    cls26.length == 640 &&
    cls26.all (fun c => c.anchorWord.length == 5 && c.anchorLayer ≤ 26) &&
    (List.range 26).all (fun l => layerCount cls26 l == 24) &&
    layerCount cls26 26 == 16 &&
    cls4.length == 148 &&
    cls4.all (fun c => c.anchorWord.length == 7 && c.anchorLayer ≤ 1) &&
    layerCount cls4 0 == 96 && layerCount cls4 1 == 52

end CslibFrontierTests.PCPWrappedDeBruijn
