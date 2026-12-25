/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagAugmentedSearch
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagEncoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.WordRAM.Trace.AugmentedFreeSitesPolyTime
import CslibFrontier.Computability.WordRAM.Trace.CircuitDagSortBuilderPolyTime

/-!
# The augmented public circuit DAG in polynomial time

`DagState.buildAugmentedGraphRaw` assembles the circuit DAG of the augmented public circuit from
the event circuitry of the public clock and of the writer's clock, the public clock's memory check
on a slice of the advice, and the writer's memory check. For fixed uniform families and a fixed
program, its DAG is `augmentedDagSlice`. This file shows that `augmentedDagSlice` is
polynomial-time in the word width, the counts and the advice slice, and that every node of the DAG
the builder returns satisfies the family conditions that the polynomial-time queries on the DAG
need.

These conditions are `AugNodeFamOk`, from `CircuitDagEncoding`. The family of a `.pi` or
`.balanced` node on `n` inputs with `m` members satisfies `AugFamily.ValidBounds`, so its input
members are found without the fallback `List.range m` of `AugFamily.inputMembers`. The operator
node of a `.balanced` node with members has at most `cap` outputs under the cache, which bounds the
output ranges that a search inside the node visits. The only `.balanced` nodes of the DAG are the
adjacent-row checks of the two memory checkers, whose operator is a single AND gate, so `1 ≤ cap`
suffices.

## Main results

* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.augmentedDagSlice_polyTime`:
  `augmentedDagSlice` is polynomial-time for fixed families, program and destination register, in
  a unary word width, binary numbers and binary advice slices.
* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.buildAugmentedGraphRaw_allNodesFamOk`: every
  node of the DAG built by `DagState.buildAugmentedGraphRaw` satisfies `AugNodeFamOk K cap` for a
  valid cache `K` and `1 ≤ cap`.
* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.augOutPreBound_polyTime`,
  `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.augRemBound_polyTime`: the output and search
  bounds of `CircuitDagAugmentedSearch` are polynomial-time in unary word width and register count
  and binary counts.
* `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.actionClockOutPreBound_polyTime`,
  `Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime.eventCircuitryOutPreBound_polyTime`: the output
  bounds of the action clock and of the event circuitry are polynomial-time in unary widths.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime

open Circuits Circuits.Boolean Circuits.Boolean.DagState Turing.MultiTapeTM
open Jobs PublicWiring RowAdjacency OutputBuses PublicClock

/-! ### Polynomial time of the DAG -/

section PolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

attribute [local fun_prop] dagState_push_polyTime augNode_comp_polyTime augNode_append_polyTime
  augNode_parallel_polyTime augNode_wire_polyTime wireExpr_affine_polyTime
  wireExpr_digits_polyTime wireExpr_cond_polyTime buildEventCircuitryRaw_polyTime
  buildAdviceTraceCheckSlice_polyTime buildAugmentedWriterCheck_nil_polyTime
  eDagState_nodes_polyTime eAugDag_mk_polyTime clockLeaves_ofFamilies_polyTime

/-- `augmentedDagSlice` is polynomial-time for fixed uniform families, program and destination
register, as a function of the word width `w` in unary, of `n`, `t`, `pc`, `adviceLen` and `base`
in binary, and of the advice slices `addrs` and `vals` as lists of binary numbers. -/
theorem augmentedDagSlice_polyTime (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23)
    {w n t pc adviceLen base : γ → ℕ} {addrs vals : γ → List ℕ}
    (hw : ComputableInPolyTime w encIn encUnary) (hn : ComputableInPolyTime n encIn encNat)
    (ht : ComputableInPolyTime t encIn encNat) (hpc : ComputableInPolyTime pc encIn encNat)
    (hadv : ComputableInPolyTime adviceLen encIn encNat)
    (hbase : ComputableInPolyTime base encIn encNat)
    (haddrs : ComputableInPolyTime addrs encIn (encList encNat))
    (hvals : ComputableInPolyTime vals encIn (encList encNat)) :
    ComputableInPolyTime
      (fun z => augmentedDagSlice emit addr sel cmp family alu (w z) (n z) (t z) p (pc z) dst
        (adviceLen z) (base z) (addrs z) (vals z))
      encIn eAugDag := by
  dsimp only [augmentedDagSlice, buildAugmentedGraphRaw, buildCheckMemorySlice,
    buildAttachWriterInput, toDag, DagWires.probePinsExpr, DagWires.writerSourceExpr,
    DagWires.writerInputsExpr, clockWidth, rowWidth, WireExpr.idE, WireExpr.shiftE]
  fun_prop

end PolyTime

/-! ### Family conditions of the nodes -/

section FamOk

variable {D : Dag WireExpr SubstExpr AugFamily} {K : DagCache} {cap : ℕ}
  {s : DagState WireExpr SubstExpr AugFamily}

-- Every node of a builder state satisfies the family conditions.
private def StateFamOk (K : DagCache) (cap : ℕ) (s : DagState WireExpr SubstExpr AugFamily) :
    Prop :=
  ∀ x ∈ s.nodes, AugNodeFamOk K cap x

private theorem push_famOk_iff {x : DagNode WireExpr SubstExpr AugFamily} :
    StateFamOk K cap (s.push x).1 ↔ StateFamOk K cap s ∧ AugNodeFamOk K cap x := by
  simp only [StateFamOk, push, List.forall_mem_append, List.forall_mem_singleton]

private theorem buildSortTraceAux_famOk {r cmpT cmpF d : ℕ} :
    StateFamOk K cap (buildSortTraceAux r cmpT cmpF d s).1 ↔ StateFamOk K cap s := by
  induction d generalizing s with
  | zero => simp only [buildSortTraceAux, push_famOk_iff, AugNodeFamOk, and_true]
  | succ d ih =>
    simp only [buildSortTraceAux, buildLayer, buildHalves, buildChain, push_famOk_iff,
      AugNodeFamOk, and_true, ih]

private theorem buildUnsortAux_famOk {r sw d : ℕ} :
    StateFamOk K cap (buildUnsortAux r sw d s).1 ↔ StateFamOk K cap s := by
  induction d generalizing s with
  | zero => simp only [buildUnsortAux, push_famOk_iff, AugNodeFamOk, and_true]
  | succ d ih =>
    simp only [buildUnsortAux, buildUnlayer, buildUnhalves, buildUnchain, push_famOk_iff,
      AugNodeFamOk, and_true, ih]

-- The event circuitry adds `.pi` nodes of broadcast families, which satisfy `ValidBounds`, and
-- no `.balanced` node.
private theorem buildEventCircuitryRaw_famOk {r w k t : ℕ} {L : ClockLeaves} :
    StateFamOk K cap (s.buildEventCircuitryRaw r w k t L).1 ↔ StateFamOk K cap s := by
  dsimp only [buildEventCircuitryRaw, buildActionClockRaw, buildAfterFetch, buildJointRaw,
    buildFetchRowsRaw, buildFetchRaw, buildCompactLookup, buildInstructionDecoder,
    buildRouteValues, buildUnsort, buildSortTrace, buildBroadcast, buildPrepare, buildShiftRows,
    buildRowAux, buildJoin, buildComparisonBankRaw, buildEmitRowRaw]
  simp only [buildSortTraceAux_famOk, buildUnsortAux_famOk, push_famOk_iff, AugNodeFamOk,
    AugFamily.ValidBounds, le_refl, and_true, implies_true]
  exact and_iff_left fun h h0 => by rw [h0, Nat.mul_zero] at h; exact Nat.lt_irrefl 0 h

-- The memory checker adds one `.balanced` node, whose operator is an AND gate with one output.
private theorem buildTraceCheck_famOk (hK : K.Valid D) (hcap : 1 ≤ cap) {d a w : ℕ}
    (hIn : (s.buildTraceCheck d a w).1.InDag D) (hs : StateFamOk K cap s) :
    StateFamOk K cap (s.buildTraceCheck d a w).1 := by
  dsimp only [buildTraceCheck] at hIn ⊢
  set p4 := (((s.buildBitonicSort _ d).1.push _).1.push _).1.push
    (.leaf 2 (Circuit.oneGate (σ := signature) .and id).code)
  have hop := inDag_push_getElem? (inDag_push_prev (inDag_push_prev (inDag_push_prev hIn)))
  have hout : K.outputCount p4.2 = 1 := by
    rw [(hK p4.2).2.1, D.code_of_getElem? hop (by simp [DagNode.children])]
    simp [DagNode.eval, Circuit.code]
  simp only [p4, buildBitonicSort, buildSortTrace, buildSortTraceAux_famOk, push_famOk_iff,
    AugNodeFamOk, and_true] at hs ⊢
  exact ⟨hs, fun _ => le_rfl, fun _ => hout.trans_le hcap⟩

private theorem buildAdviceTraceCheckSlice_famOk (hK : K.Valid D) (hcap : 1 ≤ cap)
    {a w n adviceLen base : ℕ} {addrs vals : List ℕ}
    (hIn : (s.buildAdviceTraceCheckSlice a w n adviceLen base addrs vals).1.1.InDag D)
    (hs : StateFamOk K cap s) :
    StateFamOk K cap (s.buildAdviceTraceCheckSlice a w n adviceLen base addrs vals).1.1 := by
  dsimp only [buildAdviceTraceCheckSlice] at hIn ⊢
  exact push_famOk_iff.2 ⟨buildTraceCheck_famOk hK hcap (inDag_push_prev hIn)
    (push_famOk_iff.2 ⟨hs, trivial⟩), trivial⟩

/-- Every node of the DAG built by `DagState.buildAugmentedGraphRaw` satisfies
`AugNodeFamOk K cap`, for a valid cache `K` of that DAG and `1 ≤ cap`. -/
theorem buildAugmentedGraphRaw_allNodesFamOk {origL writL : ClockLeaves}
    {r w n t pc adviceLen base : ℕ} {addrs vals : List ℕ}
    (hK : K.Valid (buildAugmentedGraphRaw origL writL r w n t pc adviceLen base addrs vals).1)
    (hcap : 1 ≤ cap) :
    AllNodesFamOk (buildAugmentedGraphRaw origL writL r w n t pc adviceLen base addrs vals).1
      K cap := by
  dsimp only [buildAugmentedGraphRaw, buildAttachWriterInput] at hK ⊢
  set p1 := (empty : DagState WireExpr SubstExpr AugFamily).buildEventCircuitryRaw r (w + 1)
    (busWidth r (w + 1) pc t) t origL
  set p2 := p1.1.buildCheckMemorySlice _ _ t (w + 1) adviceLen base addrs vals p1.2
  set p3 := p2.1.1.buildEventCircuitryRaw 40 (w + 1) _ _ writL
  set p7 := DagState.buildAugmentedWriterCheck
    ((((((p3.1.push _).1.push _).1.push _).1.push _).1.push _).1) (a := w + 1 + 1) (w := w)
    (t * 3) _ _ [] _ _
  set G := (((p7.1.push _).1.push _).1.push _).1.toDag _
  have hIn7 : p7.1.InDag G :=
    inDag_push_prev (inDag_push_prev (inDag_push_prev (inDag_toDag _ _)))
  have hIn2 : p2.1.1.InDag G := ((PureBuilder.buildEventCircuitryRaw ..).extends _).inDag
    (inDag_push_prev (inDag_push_prev (inDag_push_prev (inDag_push_prev (inDag_push_prev
      (((PureBuilder.buildAugmentedWriterCheck ..).extends _).inDag hIn7))))))
  have h2 : StateFamOk K cap p2.1.1 := by
    dsimp only [p2, buildCheckMemorySlice] at hIn2 ⊢
    replace hIn2 := inDag_push_prev (inDag_push_prev (inDag_push_prev hIn2))
    simpa only [push_famOk_iff, AugNodeFamOk, and_true] using
      buildAdviceTraceCheckSlice_famOk hK hcap hIn2 (by
        simpa only [p1, push_famOk_iff, AugNodeFamOk, and_true, buildEventCircuitryRaw_famOk]
          using (by simp [StateFamOk, empty] : StateFamOk K cap empty))
  have h7 : StateFamOk K cap p7.1 := by
    dsimp only [p7, buildAugmentedWriterCheck, buildAugmentedReadCheck, buildAdviceTraceCheck]
      at hIn7 ⊢
    simp only [push_famOk_iff, AugNodeFamOk, and_true]
    refine buildAdviceTraceCheckSlice_famOk hK hcap (inDag_push_prev (inDag_push_prev hIn7)) ?_
    simpa only [p3, push_famOk_iff, AugNodeFamOk, and_true, buildEventCircuitryRaw_famOk] using h2
  exact push_famOk_iff.2 ⟨push_famOk_iff.2 ⟨push_famOk_iff.2 ⟨h7, trivial⟩, trivial⟩, trivial⟩

end FamOk

/-! ### The search budget bounds -/

section Bounds

open ComputableInPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

attribute [local fun_prop] pcBits_polyTime batchLookupDepth_polyTime

/-- `actionClockOutPreBound` is polynomial-time, with the leaves encoded by `eClockLeaves`, `r` and
`w` in unary, and the result in unary. -/
@[local fun_prop]
theorem actionClockOutPreBound_polyTime {L : γ → ClockLeaves} {r w : γ → ℕ}
    (hL : ComputableInPolyTime L encIn eClockLeaves) (hr : ComputableInPolyTime r encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary) :
    ComputableInPolyTime (fun z => actionClockOutPreBound (L z) (r z) (w z)) encIn encUnary := by
  dsimp only [actionClockOutPreBound, aluWidth]
  fun_prop

@[local fun_prop]
private theorem actionClockArgPrevBound_polyTime {L : γ → ClockLeaves} {r w t : γ → ℕ}
    (hL : ComputableInPolyTime L encIn eClockLeaves) (hr : ComputableInPolyTime r encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary) (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun z => actionClockArgPrevBound (L z) (r z) (w z) (t z))
      encIn encUnary := by
  dsimp only [actionClockArgPrevBound, aluWidth]
  fun_prop

/-- `eventCircuitryOutPreBound` is polynomial-time, with the leaves encoded by `eClockLeaves`, `r`,
`w` and `k` in unary, and the result in unary. -/
@[local fun_prop]
theorem eventCircuitryOutPreBound_polyTime {L : γ → ClockLeaves} {r w k : γ → ℕ}
    (hL : ComputableInPolyTime L encIn eClockLeaves) (hr : ComputableInPolyTime r encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary) (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun z => eventCircuitryOutPreBound (L z) (r z) (w z) (k z))
      encIn encUnary := by
  dsimp only [eventCircuitryOutPreBound, rowWidth, actionWidth, packetWidth]
  fun_prop

@[local fun_prop]
private theorem eventCircuitryArgPrevBound_polyTime {L : γ → ClockLeaves} {r w k t : γ → ℕ}
    (hL : ComputableInPolyTime L encIn eClockLeaves) (hr : ComputableInPolyTime r encIn encUnary)
    (hw : ComputableInPolyTime w encIn encUnary) (hk : ComputableInPolyTime k encIn encUnary)
    (ht : ComputableInPolyTime t encIn encNat) :
    ComputableInPolyTime (fun z => eventCircuitryArgPrevBound (L z) (r z) (w z) (k z) (t z))
      encIn encUnary := by
  dsimp only [eventCircuitryArgPrevBound, rowWidth, actionWidth, packetWidth]
  fun_prop

/-- `augOutPreBound` is polynomial-time, with the leaves encoded by `eClockLeaves`, `r` and `w` in
unary, `n`, `t` and `pc` in binary, and the result in unary. -/
theorem augOutPreBound_polyTime {origL writL : γ → ClockLeaves} {r w n t pc : γ → ℕ}
    (horig : ComputableInPolyTime origL encIn eClockLeaves)
    (hwrit : ComputableInPolyTime writL encIn eClockLeaves)
    (hr : ComputableInPolyTime r encIn encUnary) (hw : ComputableInPolyTime w encIn encUnary)
    (hn : ComputableInPolyTime n encIn encNat) (ht : ComputableInPolyTime t encIn encNat)
    (hpc : ComputableInPolyTime pc encIn encNat) :
    ComputableInPolyTime
      (fun z => augOutPreBound (origL z) (writL z) (r z) (w z) (n z) (t z) (pc z))
      encIn encUnary := by
  dsimp only [augOutPreBound]
  fun_prop

/-- `augRemBound` is polynomial-time, with the leaves encoded by `eClockLeaves`, `r` and `w` in
unary, `n`, `t`, `pc` and `adviceLen` in binary, and the result in unary. -/
theorem augRemBound_polyTime {origL writL : γ → ClockLeaves} {r w n t pc adviceLen : γ → ℕ}
    (horig : ComputableInPolyTime origL encIn eClockLeaves)
    (hwrit : ComputableInPolyTime writL encIn eClockLeaves)
    (hr : ComputableInPolyTime r encIn encUnary) (hw : ComputableInPolyTime w encIn encUnary)
    (hn : ComputableInPolyTime n encIn encNat) (ht : ComputableInPolyTime t encIn encNat)
    (hpc : ComputableInPolyTime pc encIn encNat)
    (hadv : ComputableInPolyTime adviceLen encIn encNat) :
    ComputableInPolyTime
      (fun z => augRemBound (origL z) (writL z) (r z) (w z) (n z) (t z) (pc z) (adviceLen z))
      encIn encUnary := by
  have hW := unary_add' hw (const 1)
  have hu : ComputableInPolyTime (fun z => PublicCount.writerTicks (w z + 1) (n z) (t z))
      encIn encNat := by fun_prop
  have hkOrig : ComputableInPolyTime (fun z => RowAdjacency.busWidth (r z) (w z + 1) (pc z) (t z))
      encIn encUnary := by fun_prop
  have hkWriter : ComputableInPolyTime (fun z =>
      RowAdjacency.busWidth 40 (w z + 1) 0 (PublicCount.writerTicks (w z + 1) (n z) (t z)))
      encIn encUnary := by fun_prop
  have hBorig := eventCircuitryOutPreBound_polyTime horig hr hW hkOrig
  have hCorig := eventCircuitryArgPrevBound_polyTime horig hr hW hkOrig ht
  have hBw := eventCircuitryOutPreBound_polyTime hwrit (const (encOut := encUnary) 40) hW hkWriter
  have hCw := eventCircuitryArgPrevBound_polyTime hwrit (const (encOut := encUnary) 40) hW hkWriter
    hu
  have hdAdv := binary_clog_two.comp (binary_add' hadv ht)
  have hdW := binary_clog_two.comp (by fun_prop : ComputableInPolyTime (fun z => (t z * 3 +
    PublicCount.writerTicks (w z + 1) (n z) (t z)) +
      Jobs.Writer.StreamPipeline.bitCount (w z + 1) (n z) (t z)) encIn encNat)
  have hW1 := unary_add' hW (const 1)
  have hpw := unary_add' (unary_add' hW1 hW) (const 1)
  have hCatc {f : γ → ℕ} (hf : ComputableInPolyTime f encIn encUnary) :
      ComputableInPolyTime (fun z =>
        4 * ((w z + 1 + 1 + f z) + ((w z + 1 + 1 + (w z + 1 + (w z + 1))) + 1)) *
          (49 * f z + 79) + 2) encIn encUnary :=
    unary_add' (unary_mul' (unary_mul' (const 4)
      (unary_add' (unary_add' hW1 hf) (unary_add' (unary_add' hW1 (unary_add' hW hW)) (const 1))))
      (unary_add' (unary_mul' (const 49) hf) (const 79))) (const 2)
  have hCo := unary_add' (unary_add' (const 1)
    (unary_mul' hBorig (unary_add' (unary_mul' hpw (hCatc hdAdv)) (const 4)))) hCorig
  have hCwChk := unary_add' (unary_mul' (unary_add' (const 2) hpw)
    (unary_add' (unary_mul' (unary_add' (const 1) hpw) (hCatc hdW)) (const 2))) (const 2)
  exact unary_add' (unary_add' (const 1)
    (unary_mul' (unary_add' (unary_mul' hBorig (const 2)) hBw)
      (unary_add' (unary_mul' (unary_add' (const 4) hpw) hCwChk) (const 4))))
    (unary_add' (unary_add' hCo hCw) (const 2))

end Bounds

end Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime
