/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagEventPreBuildOk
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.WordRAM.Trace.AugmentedFreeSitesPolyTime
import CslibFrontier.Computability.WordRAM.Trace.CircuitDagAugmentedGraphPolyTime
import CslibFrontier.Computability.WordRAM.Trace.CircuitDagCheckerPreBuildOk
import CslibFrontier.Computability.WordRAM.Trace.CircuitDagSortBuilderPolyTime

/-!
# Global step budgets of the output-preimage machine on the augmented public circuit

`DagState.buildAugmentedGraphRaw` builds the circuit DAG of the augmented public circuit from the
event circuitry of the public clock and of the writer's clock, the public clock's memory check on
a slice of the advice, the input stage `DagState.buildAttachWriterInput` and the writer's memory
check. `CircuitDagEventPreBuildOk` and `CircuitDagCheckerPreBuildOk` give the two clocks and the
two memory checks their budgets `PreNodeOk`: the steps of the output descent, the number of outputs
in an answer of `Dag.outPreimagesDesc` and the steps of the output-preimage machine. This file adds
the input stage and assembles the parts, with the node rules of `CircuitDagPreBuildOk` for the
nodes in between, into global budgets for every node of the DAG, and shows that these budgets are
computable in polynomial time.

The budgets are what the assembly gives. The output-descent budget `augOutSteps` is that of the
root: the larger of the two clock sides, plus the writer's memory check and its wirings. The cap
`augPreCap` is the largest of the sorter caps of the two instruction lookups, the record caps of
the two memory checkers and the output bound of the root. The machine budget `augPreSteps` is the
larger of the sorter budget of the two memory checkers and that of the root, which runs the
writer's memory check once per output of the clock side.

## Main definitions

* `augOutSteps`, `augPreCap`, `augPreSteps`: the global budgets of
  `DagState.buildAugmentedGraphRaw`.

## Main results

* `buildAugmentedGraphRaw_allPreNodesOk`: every node of the DAG built by
  `DagState.buildAugmentedGraphRaw` meets the global budgets `augOutSteps`, `augPreCap` and
  `augPreSteps` of the machine with the query `AugFamily.inputMembersBounded`.
* `DagPolyTime.augOutSteps_polyTime`, `DagPolyTime.augPreCap_polyTime`,
  `DagPolyTime.augPreSteps_polyTime`: the budgets are computable in polynomial time, in unary.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler

open Circuits.Boolean Jobs PublicCount RowAdjacency

/-! ### The budgets -/

/-- The output-descent budget of every node of `DagState.buildAugmentedGraphRaw`, that of its
root. With `dO` and `dW` the sorting depths of the instruction lookups of the public and the
writer's clock, and `dA` and `dC` those of the public and the writer's memory checker, it is the
larger of `37 * dO * dO + 78 * dO + 109 + (25 * dA * dA + 54 * dA + 29)` (the public clock with its
memory check) and `37 * dW * dW + 78 * dW + 109` (the writer's clock), plus
`25 * dC * dC + 54 * dC + 39` (the writer's memory check and the nodes above it). -/
def augOutSteps (origL writL : ClockLeaves) (w n t adviceLen : ℕ) : ℕ :=
  let W := w + 1
  let u := writerTicks W n t
  let dO := batchLookupCircuit.depth t (pcBits origL.progLen)
  let dW := batchLookupCircuit.depth u (pcBits writL.progLen)
  let dA := Nat.clog 2 (adviceLen + t)
  let dC := Nat.clog 2 ((t * 3 + u) + Writer.StreamPipeline.bitCount W n t)
  max (37 * dO * dO + 78 * dO + 109 + (25 * dA * dA + 54 * dA + 29))
    (37 * dW * dW + 78 * dW + 109) + (25 * dC * dC + 54 * dC + 39)

/-- The length cap of the output-preimage machine on `DagState.buildAugmentedGraphRaw`: the
largest of the sorter cap `4 * (k + 1 + (5 + (W + (W + W))))` of the two instruction lookups, with
`k` the larger program-counter width, the record cap of the two memory checkers at the larger
sorting depth `max dA dC`, and the output bound `max (Bo * 2) Bw * 2` of the root, where `Bo` and
`Bw` are the output bounds of the event circuitry of the public and the writer's clock. -/
@[expose] def augPreCap (origL writL : ClockLeaves) (r w n t pc adviceLen : ℕ) : ℕ :=
  let W := w + 1
  let u := writerTicks W n t
  let dA := Nat.clog 2 (adviceLen + t)
  let dC := Nat.clog 2 ((t * 3 + u) + Writer.StreamPipeline.bitCount W n t)
  max (4 * (max (pcBits origL.progLen) (pcBits writL.progLen) + 1 + (5 + (W + (W + W)))))
    (max (20 * (((W + 1) + max dA dC) + (((W + 1) + (W + W)) + 1)) + 10)
      (max (eventCircuitryOutPreBound origL r W (busWidth r W pc t) * 2)
        (eventCircuitryOutPreBound writL 40 W (busWidth 40 W 0 u)) * 2))

/-- The machine budget of every node of `DagState.buildAugmentedGraphRaw`: the largest of the
sorter budgets `35 * d * d + 70 * d + 9` of the two memory checkers, at their sorting depths
`d = dA` and `d = dC`, and the budget of the root. The root runs the clock side, whose budget is the
larger of the public clock with its memory check and the writer's clock, plus four, and then, once
per output of the clock side, the writer's memory check with the wiring and append above it (budget
ten) and one step of the composition, plus two. -/
def augPreSteps (origL writL : ClockLeaves) (r w n t pc adviceLen : ℕ) : ℕ :=
  let W := w + 1
  let u := writerTicks W n t
  let dA := Nat.clog 2 (adviceLen + t)
  let dC := Nat.clog 2 ((t * 3 + u) + Writer.StreamPipeline.bitCount W n t)
  let Bo := eventCircuitryOutPreBound origL r W (busWidth r W pc t)
  let Bw := eventCircuitryOutPreBound writL 40 W (busWidth 40 W 0 u)
  max (max (35 * dA * dA + 70 * dA + 9) (35 * dC * dC + 70 * dC + 9))
    (max (eventCircuitryPreSteps origL r W (busWidth r W pc t) t + Bo * 9 + 2)
      (eventCircuitryPreSteps writL 40 W (busWidth 40 W 0 u) u) + 4 + max (Bo * 2) Bw * 11 + 2)

end Cslib.WordRAM.RegisterTrace.Compiler

/-! ### Every node meets the budgets -/

namespace Cslib.Circuits.Boolean

open WordRAM.RegisterTrace WordRAM.RegisterTrace.Compiler WordRAM.RegisterTrace.Jobs
open WordRAM.RegisterTrace.Compiler.PublicCount WordRAM.RegisterTrace.Compiler.RowAdjacency

section Bounds

variable {D : Dag WireExpr SubstExpr AugFamily} {K : DagCache}
  {members : AugFamily → ℕ → ℕ → ℕ → List ℕ}

open scoped DagState

-- The input stage of `EventOutput.attachWriter`: two parallel pairs around an identity wiring.
private theorem buildAttachWriterInput_preNodeOk (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) {outSteps cap preSteps x y n orig writ osO Bo psO osW Bw psW : ℕ}
    {st : DagState WireExpr SubstExpr AugFamily}
    (hO : PreNodeOk members D K outSteps cap orig osO Bo psO)
    (hW : PreNodeOk members D K outSteps cap writ osW Bw psW) (hBo : 1 ≤ Bo) (hcap : 1 ≤ cap)
    (hOS : max osO osW + 4 ≤ outSteps) (hPS : max psO psW + 4 ≤ preSteps)
    (hIn : (st.buildAttachWriterInput x y n orig writ).1.InDag D)
    (hAll : AllPreNodesOk members D K st.nodes.length outSteps cap preSteps) :
    AllPreNodesOk members D K (st.buildAttachWriterInput x y n orig writ).1.nodes.length outSteps
        cap preSteps ∧
      PreNodeOk members D K outSteps cap (st.buildAttachWriterInput x y n orig writ).2
        (max osO osW + 4) (max Bo Bw) (max psO psW + 4) := by
  dsimp only [DagState.buildAttachWriterInput] at hIn ⊢
  peel_pushes hIn => [h1x, h2x, h3x]
  have hN1 := preNodeOk_parallel hD hB hK h1x hO hW
  have hN2 := preNodeOk_idE hD hB hK members outSteps cap h2x hcap
  have hN3 := preNodeOk_parallel hD hB hK h3x hN1 hN2
  refine ⟨((hAll.push_self hN1 ?_ ?_).push_self hN2 ?_ ?_).push_self hN3 ?_ ?_,
    hN3.mono ?_ ?_ ?_⟩ <;> omega

-- The budgets bound every requirement of the parts, in the forms in which the parts state them.
private theorem augBudgets_le (origL writL : ClockLeaves) (r w n t pc adviceLen : ℕ) :
    let u := writerTicks (w + 1) n t
    let dO := batchLookupCircuit.depth t (pcBits origL.progLen)
    let dW := batchLookupCircuit.depth u (pcBits writL.progLen)
    let dA := Nat.clog 2 (adviceLen + t)
    let dC := Nat.clog 2 ((t * 3 + u) + Writer.StreamPipeline.bitCount (w + 1) n t)
    let Bo := eventCircuitryOutPreBound origL r (w + 1) (busWidth r (w + 1) pc t)
    let Bw := eventCircuitryOutPreBound writL 40 (w + 1) (busWidth 40 (w + 1) 0 u)
    let O := augOutSteps origL writL w n t adviceLen
    let C := augPreCap origL writL r w n t pc adviceLen
    let P := augPreSteps origL writL r w n t pc adviceLen
    4 * (pcBits origL.progLen + 1 + (5 + (w + 1 + (w + 1 + (w + 1))))) ≤ C ∧
    4 * (pcBits writL.progLen + 1 + (5 + (w + 1 + (w + 1 + (w + 1))))) ≤ C ∧
    20 * ((w + 1 + 1 + max dA dC) + ((w + 1 + 1 + (w + 1 + (w + 1))) + 1)) + 10 ≤ C ∧
    max (Bo * 2) Bw * 2 ≤ C ∧
    37 * dO * dO + 78 * dO + 109 + 25 * dA * dA + 54 * dA + 29 + (25 * dC * dC + 54 * dC + 39) ≤
      O ∧
    37 * dW * dW + 78 * dW + 109 + (25 * dC * dC + 54 * dC + 39) ≤ O ∧
    35 * dA * dA + 70 * dA + 9 ≤ P ∧ 35 * dC * dC + 70 * dC + 9 ≤ P ∧
    max (eventCircuitryPreSteps origL r (w + 1) (busWidth r (w + 1) pc t) t + Bo * 9 + 2)
      (eventCircuitryPreSteps writL 40 (w + 1) (busWidth 40 (w + 1) 0 u) u) + 4 +
      max (Bo * 2) Bw * 11 + 2 ≤ P := by
  dsimp only [augOutSteps, augPreCap, augPreSteps]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

-- The clock side of the augmented public circuit: the public clock with its memory check and the
-- writer's clock, joined by `DagState.buildAttachWriterInput`.
private theorem clockSide_preNodeOk (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) (origL writL : ClockLeaves) (r w n t pc adviceLen base : ℕ)
    (addrs vals : List ℕ) :
    let W := w + 1
    let u := writerTicks W n t
    let x := PublicClock.clockWidth (OutputBuses.rowWidth r (busWidth r W pc t)) (W + 1) t
    let y := PublicClock.clockWidth (OutputBuses.rowWidth 40 (busWidth 40 W 0 u)) (W + 1) u
    let p1 := DagState.empty.buildEventCircuitryRaw r W (busWidth r W pc t) t origL
    let p2 := p1.1.buildCheckMemorySlice x (t * ((r + 2) * 1)) t W adviceLen base addrs vals p1.2
    let p3 := p2.1.1.buildEventCircuitryRaw 40 W (busWidth 40 W 0 u) u writL
    let p4 := p3.1.buildAttachWriterInput x y (Writer.StreamPipeline.bitCount W n t) p2.1.2 p3.2
    let dO := batchLookupCircuit.depth t (pcBits origL.progLen)
    let dW := batchLookupCircuit.depth u (pcBits writL.progLen)
    let dA := Nat.clog 2 (adviceLen + t)
    let Bo := eventCircuitryOutPreBound origL r W (busWidth r W pc t)
    let Bw := eventCircuitryOutPreBound writL 40 W (busWidth 40 W 0 u)
    let O := augOutSteps origL writL w n t adviceLen
    let C := augPreCap origL writL r w n t pc adviceLen
    let P := augPreSteps origL writL r w n t pc adviceLen
    ∀ q, p4 = q → q.1.InDag D →
      AllPreNodesOk AugFamily.inputMembersBounded D K q.1.nodes.length O C P ∧
        PreNodeOk AugFamily.inputMembersBounded D K O C q.2
          (max (37 * dO * dO + 78 * dO + 109 + 25 * dA * dA + 54 * dA + 29)
            (37 * dW * dW + 78 * dW + 109) + 4) (max (Bo * 2) Bw)
          (max (eventCircuitryPreSteps origL r W (busWidth r W pc t) t + Bo * 9 + 2)
            (eventCircuitryPreSteps writL 40 W (busWidth 40 W 0 u) u) + 4) := by
  dsimp only
  rintro _ rfl hIn4
  have hIn3 := ((PureBuilder.buildAttachWriterInput ..).extends _).inDag hIn4
  have hIn2 := ((PureBuilder.buildEventCircuitryRaw ..).extends _).inDag hIn3
  have hIn1 := ((PureBuilder.buildCheckMemorySlice ..).extends _).inDag hIn2
  obtain ⟨c1, c2, c3, c4, o1, o2, q1, q2, q3⟩ := augBudgets_le origL writL r w n t pc adviceLen
  have hBo := eventCircuitryOutPreBound_pos origL r (w + 1) (busWidth r (w + 1) pc t)
  obtain ⟨hA1, hN1⟩ := buildEventCircuitryRaw_preNodeOk hD hB hK
    (outSteps := augOutSteps origL writL w n t adviceLen)
    (cap := augPreCap origL writL r w n t pc adviceLen)
    (preSteps := augPreSteps origL writL r w n t pc adviceLen) (by omega) hIn1
    (fun _ hj => absurd hj (Nat.not_lt_zero _)) (by omega) (by omega)
  obtain ⟨hA2, hN2⟩ := buildCheckMemorySlice_preNodeOk hD hB hK (w := w + 1) (t := t)
    (adviceLen := adviceLen) (base := base) (addrs := addrs) (vals := vals)
    (n := PublicClock.clockWidth (OutputBuses.rowWidth r (busWidth r (w + 1) pc t)) (w + 1 + 1) t)
    (checks := t * ((r + 2) * 1)) hBo hN1 (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega) hA1 hIn2
  obtain ⟨hA3, hN3⟩ := buildEventCircuitryRaw_preNodeOk hD hB hK (by omega) hIn3 hA2 (by omega)
    (by omega)
  exact buildAttachWriterInput_preNodeOk hD hB hK hN2 hN3 (by omega) (by omega) (by omega)
    (by omega) hIn4 hA3

/-- **The augmented public circuit.** Let `D` be the `Dag` built by
`DagState.buildAugmentedGraphRaw` on any arguments, let its children precede their parents and
its wires be bounded, and let the cache `K` be valid for `D`. Then every node of `D` meets the
global budgets `augOutSteps`, `augPreCap` and `augPreSteps` of the output-preimage machine with
the query `AugFamily.inputMembersBounded`. -/
theorem buildAugmentedGraphRaw_allPreNodesOk {origL writL : ClockLeaves}
    {r w n t pc adviceLen base : ℕ} {addrs vals : List ℕ} (hD : D.ChildrenEarlier)
    (hB : D.WiresBounded) (hK : K.Valid D)
    (hEq : D = (DagState.buildAugmentedGraphRaw origL writL r w n t pc adviceLen base
      addrs vals).1) :
    AllPreNodesOk AugFamily.inputMembersBounded D K D.nodes.length
      (augOutSteps origL writL w n t adviceLen) (augPreCap origL writL r w n t pc adviceLen)
      (augPreSteps origL writL r w n t pc adviceLen) := by
  have hIn : ∀ {s : DagState WireExpr SubstExpr AugFamily} {i}, D = s.toDag i → s.InDag D :=
    fun h => h ▸ DagState.inDag_toDag _ _
  dsimp only [DagState.buildAugmentedGraphRaw] at hEq
  replace hIn := hIn hEq
  rw [congrArg (·.nodes.length) hEq]
  dsimp only [DagState.toDag]
  peel_pushes hIn => [h8x, h9x, h10x]
  have hIn7 := hIn
  replace hIn := ((PureBuilder.buildAugmentedWriterCheck ..).extends _).inDag hIn
  peel_pushes hIn => [h5x, h6x]
  generalize hq : DagState.buildAttachWriterInput _ _ _ _ _ _ = q at *
  obtain ⟨c1, c2, c3, c4, o1, o2, q1, q2, q3⟩ := augBudgets_le origL writL r w n t pc adviceLen
  have hBo := eventCircuitryOutPreBound_pos origL r (w + 1) (busWidth r (w + 1) pc t)
  obtain ⟨hA4, hN4⟩ := clockSide_preNodeOk hD hB hK origL writL r w n t pc adviceLen base addrs
    vals q hq hIn
  have hN5 := preNodeOk_idE hD hB hK AugFamily.inputMembersBounded
    (augOutSteps origL writL w n t adviceLen) (augPreCap origL writL r w n t pc adviceLen) h5x
    (by omega)
  have hN6 := preNodeOk_wire hD hB hK AugFamily.inputMembersBounded
    (augOutSteps origL writL w n t adviceLen) (augPreCap origL writL r w n t pc adviceLen) h6x
    (DagWires.nondeg_writerInputsExpr _ _ _ _ _ (DagWires.nondeg_writerSourceExpr _ _ _))
    (by rw [DagWires.fanout_writerInputsExpr]; simp only [EventOutput.probeWidth]; omega)
  obtain ⟨hA7, hAG, hN7⟩ := buildAugmentedWriterCheck_preNodeOk hD hB hK
    (by simp only [List.length_nil, Nat.zero_add]; omega)
    (by simp only [List.length_nil, Nat.zero_add]; omega)
    (by simp only [List.length_nil, Nat.zero_add]; omega) hIn7
    ((hA4.push_self hN5 (by omega) (by omega)).push_self hN6 (by omega) (by omega))
  simp only [List.length_nil, Nat.zero_add] at hN7
  have hN8 := preNodeOk_comp_allGates hD hB hK h8x hAG hN7 hN6.outS
  have hN9 := preNodeOk_append hD hB hK h9x hN5 hN8 (by omega)
  have hN10 := preNodeOk_comp hD hB hK h10x hN9 hN4 (by omega) (by omega)
  exact ((hA7.push_self hN8 (by omega) (by omega)).push_self hN9 (by omega) (by omega)).push_self
    hN10 (by omega) (by omega)

end Bounds

end Cslib.Circuits.Boolean

/-! ### The budgets are computable in polynomial time -/

namespace Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime

open Turing.MultiTapeTM ComputableInPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

attribute [local fun_prop] pcBits_polyTime batchLookupDepth_polyTime actionClockOutPreBound_polyTime
  eventCircuitryOutPreBound_polyTime

@[local fun_prop]
private theorem eventCircuitryPreSteps_polyTime {L : γ → ClockLeaves} {r w k t : γ → ℕ}
    (hL : ComputableInPolyTime L encIn eClockLeaves) (hr : ComputableInPolyTime r encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary) (hk : ComputableInPolyTime k encIn encUnary)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun z => eventCircuitryPreSteps (L z) (r z) (w z) (k z) (t z))
      encIn encUnary := by
  dsimp only [eventCircuitryPreSteps, aluWidth, OutputBuses.rowWidth, OutputBuses.actionWidth,
    OutputBuses.packetWidth]
  fun_prop

/-- `augOutSteps` is polynomial-time, with the program lengths of the leaves, `w`, `n`, `t` and
`adviceLen` in binary, and the result in unary. -/
theorem augOutSteps_polyTime {origL writL : γ → ClockLeaves} {w n t adviceLen : γ → ℕ}
    (horig : ComputableInPolyTime (fun z => (origL z).progLen) encIn encNat)
    (hwrit : ComputableInPolyTime (fun z => (writL z).progLen) encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat) (hn : ComputableInPolyTime n encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat)
    (hadv : ComputableInPolyTime adviceLen encIn encNat) :
    ComputableInPolyTime
      (fun z => augOutSteps (origL z) (writL z) (w z) (n z) (t z) (adviceLen z))
      encIn encUnary := by
  dsimp only [augOutSteps, pcBits]
  fun_prop

variable {origL writL : γ → ClockLeaves} {r w n t pc adviceLen : γ → ℕ}
  (horig : ComputableInPolyTime origL encIn eClockLeaves)
  (hwrit : ComputableInPolyTime writL encIn eClockLeaves)
  (hr : ComputableInPolyTime r encIn encUnary) (hw : ComputableInPolyTime w encIn encUnary)
  (hn : ComputableInPolyTime n encIn encNat) (ht : ComputableInPolyTime t encIn encNat)
  (hpc : ComputableInPolyTime pc encIn encNat)
  (hadv : ComputableInPolyTime adviceLen encIn encNat)

include horig hwrit hr hw hn ht hpc hadv

/-- `augPreCap` is polynomial-time, with the leaves encoded by `eClockLeaves`, `r` and `w` in
unary, `n`, `t`, `pc` and `adviceLen` in binary, and the result in unary. -/
theorem augPreCap_polyTime :
    ComputableInPolyTime
      (fun z => augPreCap (origL z) (writL z) (r z) (w z) (n z) (t z) (pc z) (adviceLen z))
      encIn encUnary := by
  dsimp only [augPreCap]
  fun_prop

/-- `augPreSteps` is polynomial-time, with the leaves encoded by `eClockLeaves`, `r` and `w` in
unary, `n`, `t`, `pc` and `adviceLen` in binary, and the result in unary. -/
theorem augPreSteps_polyTime :
    ComputableInPolyTime
      (fun z => augPreSteps (origL z) (writL z) (r z) (w z) (n z) (t z) (pc z) (adviceLen z))
      encIn encUnary := by
  dsimp only [augPreSteps]
  fun_prop

end Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime
