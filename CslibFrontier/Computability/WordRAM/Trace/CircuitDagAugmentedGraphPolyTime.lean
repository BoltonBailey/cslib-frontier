/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagAugmentedGraph
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagEncoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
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

end Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime
