/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPreBuildOk
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagAugmentedSearch
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagEncoding
import CslibFrontier.Computability.WordRAM.Trace.CircuitDagCheckerPreBuildOk

/-!
# Step budgets of the output-preimage machine in the event circuitry of a clock

`CircuitDagPreBuildOk` bundles, at one node of a circuit DAG, the budgets of the output descent
`dagOutSteps`, of the answers of `Dag.outPreimagesDesc` and of the output-preimage machine
(`PreNodeOk`), and `CircuitDagCheckerPreBuildOk` carries them through the instruction lookup.
This file carries them through the clock builders of `CircuitDagClockBuilders` and the fetch,
action and event builders of `CircuitDagEventBuilders`, up to the event circuitry
`DagState.buildEventCircuitryRaw` of a clock.

Each builder lemma extends `AllPreNodesOk` over the nodes that the builder appends, and gives
`PreNodeOk` at the node it returns. The output-descent budget of the event circuitry is that of
the instruction lookup plus a constant, so it is quadratic in the sorting depth of the lookup. Its
output bound is `eventCircuitryOutPreBound`, the bound of `CircuitDagAugmentedSearch`, and its
machine budget is a polynomial in the code lengths of the leaf circuits, the widths and the
sorting depth, `eventCircuitryPreSteps`. The instruction lookup appends `pi` nodes, so the budgets
fix the query to `AugFamily.inputMembersBounded`.

## Main definitions

* `eventCircuitryPreSteps`: the machine budget of the event circuitry of a clock.

## Main results

* `buildEventCircuitryRaw_preNodeOk`: the event circuitry of a clock whose instruction lookup has
  sorting depth `d` has output-descent budget `37 * d * d + 78 * d + 109`, output bound
  `eventCircuitryOutPreBound` and machine budget `eventCircuitryPreSteps`.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler

open Circuits.Boolean

/-- The machine budget of the event circuitry `DagState.buildEventCircuitryRaw r w k t L`: a
polynomial in the code lengths of the leaves of `L`, in `r`, `w`, `k` and in the sorting depth `d`
of the instruction lookup with `t` ticks. -/
@[expose] def eventCircuitryPreSteps (L : ClockLeaves) (r w k t : ℕ) : ℕ :=
  let d := batchLookupCircuit.depth t (pcBits L.progLen)
  let Bad := max 1 L.addrCode.2.length
  let Bpr := 1 + (w + 2) * (2 * (r * w + (w + 1)) + 2)
  let Bmid := (Bad * 33 + 1) * (2 * (aluWidth w + (r * w + (w + 1))) + 2)
  let Dw := OutputBuses.rowWidth r k
  let Bns := 2 * (2 * (Dw + (w + 1)) + 2)
  let Baux := (2 + Bns) * (2 * (Dw + (Dw + (w + 1))) + 2)
  let Bjoin := (actionClockOutPreBound L r w + Baux) *
    (2 * (OutputBuses.actionWidth r w + (Dw + (Dw + (w + 1)))) + 2)
  4 * w + 2 * (Bpr * (Bad * ((103 * d * d + 225 * d) / 2 + 115) + 12 * Bmid + 20) +
    Bns + actionClockOutPreBound L r w + Baux) +
    Bjoin * (max 1 L.allInputsCode.2.length * (2 * max 1 L.selCode.2.length + 6) + 18) + 117

end Cslib.WordRAM.RegisterTrace.Compiler

namespace Cslib.Circuits.Boolean

open WordRAM.RegisterTrace WordRAM.RegisterTrace.Compiler
open scoped DagState

/-! ### The clock builders that read no `pi` node are pure -/

namespace PureBuilder

attribute [local simp] DagState.push

private theorem buildInstructionDecoder (w : ℕ) :
    PureBuilder (fun s : DagState WireExpr SubstExpr AugFamily => s.buildInstructionDecoder w) :=
  of_eq fun _ => by simp [DagState.buildInstructionDecoder]

private theorem buildComparisonBankRaw (r w k : ℕ) (L : ClockLeaves) :
    PureBuilder (fun s : DagState WireExpr SubstExpr AugFamily =>
      s.buildComparisonBankRaw r w k L) :=
  of_eq fun _ => by simp [DagState.buildComparisonBankRaw]

private theorem buildEmitRowRaw (r w k : ℕ) (L : ClockLeaves) :
    PureBuilder (fun s : DagState WireExpr SubstExpr AugFamily => s.buildEmitRowRaw r w k L) :=
  of_eq fun _ => by simp [DagState.buildEmitRowRaw]

end PureBuilder

variable {D : Dag WireExpr SubstExpr AugFamily} {K : DagCache}
  {members : AugFamily → ℕ → ℕ → ℕ → List ℕ}

section Builders

variable (hD : D.ChildrenEarlier) (hB : D.WiresBounded) (hK : K.Valid D)
  {outSteps cap preSteps : ℕ}
include hD hB hK

/-! ### Leaves and row pins -/

private theorem preNodeOk_leaf_max1 (members : AugFamily → ℕ → ℕ → ℕ → List ℕ)
    (outSteps cap : ℕ) {i n : ℕ} {cd : List (Op × List ℕ) × List ℕ}
    (hx : D.nodes[i]? = some (.leaf n cd)) (hcap : max 1 cd.2.length ≤ cap) :
    PreNodeOk members D K outSteps cap i 1 (max 1 cd.2.length) 1 :=
  (preNodeOk_leaf hD hB hK members outSteps cap hx ((le_max_right 1 _).trans hcap)).mono le_rfl
    (le_max_right 1 _) le_rfl

-- The row-pin wiring has budgets one, `2 * (a + b) + 2` and one, also at `a = 0`, where its
-- slope-zero piece lies in a branch that no output reaches and the map is the identity.
private theorem preNodeOk_rowPins (members : AugFamily → ℕ → ℕ → ℕ → List ℕ)
    (outSteps cap : ℕ) {i n m a b t : ℕ}
    (hx : D.nodes[i]? = some (.wire n m (DagWires.rowPinsExpr a b t))) (hb : 0 < b)
    (hcap : 2 * (a + b) + 2 ≤ cap) :
    PreNodeOk members D K outSteps cap i 1 (2 * (a + b) + 2) 1 := by
  have hfan := DagWires.fanout_rowPinsExpr a b t
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hinj : ∀ x < m, ∀ y < m, (DagWires.rowPinsExpr 0 b t).eval x =
        (DagWires.rowPinsExpr 0 b t).eval y → x = y := fun x _ y _ h => by
      simpa [DagWires.rowPinsExpr, WireExpr.eval, Nat.div_add_mod] using h
    exact (preNodeOk_wire_of_eq hD hB hK members outSteps cap hx hinj
      (wirePreimagesBounded_cond_eq_of_le (fun j _ => Nat.zero_le _)
        (by simp [WireExpr.Nondeg, hb]) (hfan.trans hcap))).mono le_rfl (by omega) le_rfl
  · exact preNodeOk_wire_le hD hB hK members outSteps cap hx
      (DagWires.nondeg_rowPinsExpr t ha hb) hfan hcap

-- The register-pin wiring has budgets one, `w + 1` and one. At `k = 0` it reads no inputs, so it
-- has no outputs in a DAG with bounded wires.
private theorem preNodeOk_regPins (members : AugFamily → ℕ → ℕ → ℕ → List ℕ)
    (outSteps cap : ℕ) {i n m w k : ℕ}
    (hx : D.nodes[i]? = some (.wire n m (DagWires.regPinsExpr w k))) (hn : k = 0 → n = 0)
    (hcap : w + 1 ≤ cap) : PreNodeOk members D K outSteps cap i 1 (w + 1) 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain rfl : m = 0 := Nat.eq_zero_of_not_pos fun hm => by
      have hc := (hB.code i).2
      rw [hD.code_eq hx, D.inputs_of_getElem? hx] at hc
      simpa [DagNode.eval, DagNode.inputs, hn rfl] using
        hc _ (List.mem_map.2 ⟨0, List.mem_range.2 hm, rfl⟩)
    exact (preNodeOk_wire_of_eq hD hB hK members outSteps cap hx
      (fun _ h => absurd h (Nat.not_lt_zero _)) fun y => by
        rw [List.eq_nil_iff_forall_not_mem.2 fun j h => Nat.not_lt_zero j
          (WireExpr.mem_preimages.1 (mem_preimages_of_mem_wirePreimagesBounded h)).1]
        simp [WireExpr.preimages]).mono le_rfl (by omega) le_rfl
  · exact preNodeOk_wire_le hD hB hK members outSteps cap hx (DagWires.nondeg_regPinsExpr hk)
      (DagWires.fanout_regPinsExpr w k) hcap

/-! ### The action frontend -/

private theorem buildShiftRows_preNodeOk {rowW slotW t : ℕ}
    {st : DagState WireExpr SubstExpr AugFamily} (hcap : 2 ≤ cap) (hOS : 6 ≤ outSteps)
    (hPS : 9 ≤ preSteps) (hIn : (st.buildShiftRows rowW slotW t).1.InDag D)
    (hAll : AllPreNodesOk members D K st.nodes.length outSteps cap preSteps) :
    AllPreNodesOk members D K (st.buildShiftRows rowW slotW t).1.nodes.length outSteps cap
        preSteps ∧
      PreNodeOk members D K outSteps cap (st.buildShiftRows rowW slotW t).2 6 2 9 := by
  dsimp only [DagState.buildShiftRows] at hIn ⊢
  peel_pushes hIn => [h1x, h2x, h3x, h4x, h5x]
  have hN1 := preNodeOk_idE hD hB hK members outSteps cap h1x (by omega)
  have hN2 := preNodeOk_idE hD hB hK members outSteps cap h2x (by omega)
  have hN3 := preNodeOk_comp_one hD hB hK h3x hN1 hN2 (by omega)
  have hN4 := preNodeOk_shiftE hD hB hK members outSteps cap h4x (by omega)
  have hN5 := preNodeOk_append hD hB hK h5x hN3 hN4 (by omega)
  refine ⟨?_, hN5.mono (by omega) le_rfl (by omega)⟩
  refine ((((hAll.push_self hN1 ?_ ?_).push_self hN2 ?_ ?_).push_self hN3 ?_ ?_).push_self
    hN4 ?_ ?_).push_self hN5 ?_ ?_ <;> omega

private theorem buildPrepare_preNodeOk {r w k t : ℕ} {st : DagState WireExpr SubstExpr AugFamily}
    (hcap : 1 + (w + 2) * (2 * (r * w + (w + 1)) + 2) ≤ cap) (hOS : 13 ≤ outSteps)
    (hPS : 2 * w + 27 ≤ preSteps) (hIn : (st.buildPrepare r w k t).1.InDag D)
    (hAll : AllPreNodesOk members D K st.nodes.length outSteps cap preSteps) :
    AllPreNodesOk members D K (st.buildPrepare r w k t).1.nodes.length outSteps cap preSteps ∧
      PreNodeOk members D K outSteps cap (st.buildPrepare r w k t).2 13
        (1 + (w + 2) * (2 * (r * w + (w + 1)) + 2)) (2 * w + 27) := by
  dsimp only [DagState.buildPrepare] at hIn ⊢
  set fRP := 2 * (r * w + (w + 1)) + 2
  have hfRP : fRP ≤ (w + 2) * fRP := Nat.le_mul_of_pos_left _ (by omega)
  peel_pushes hIn => [h1x, h2x, h3x, h4x, h5x, h6x, h7x, h8x, h9x, h10x, h11x, h12x]
  have hN1 := preNodeOk_idE hD hB hK members outSteps cap h1x (by omega)
  have hN2 := preNodeOk_shiftE hD hB hK members outSteps cap h2x (by omega)
  have hN3 := preNodeOk_idE hD hB hK members outSteps cap h3x (by omega)
  have hN4 := preNodeOk_replicate hD hB hK h4x hN3
  have hN5 := preNodeOk_comp_one hD hB hK h5x hN4 hN1 (by omega)
  have hN6 := preNodeOk_regPins hD hB hK members outSteps cap h6x (fun h => by simp [h])
    (by omega)
  have hN7 := preNodeOk_replicate hD hB hK h7x hN6
  have hN8 := preNodeOk_comp_one hD hB hK h8x hN7 hN1 (by omega)
  have hN9 := preNodeOk_append hD hB hK h9x hN8 hN2 (by omega)
  have hN10 := preNodeOk_rowPins hD hB hK members outSteps cap h10x (by omega) (by omega)
  have hN11 : PreNodeOk members D K outSteps cap _ 11 ((w + 2) * fRP) (2 * w + 17) :=
    (preNodeOk_comp hD hB hK h11x hN10 hN9 (by omega)
      (show (w + 2) * fRP ≤ cap by omega)).mono le_rfl le_rfl (by omega)
  have hN12 := preNodeOk_append hD hB hK h12x hN5 hN11 (by omega)
  refine ⟨?_, hN12.mono (by omega) (by omega) (by omega)⟩
  refine (((((((((((hAll.push_self hN1 ?_ ?_).push_self hN2 ?_ ?_).push_self hN3 ?_ ?_).push_self
    hN4 ?_ ?_).push_self hN5 ?_ ?_).push_self hN6 ?_ ?_).push_self hN7 ?_ ?_).push_self
    hN8 ?_ ?_).push_self hN9 ?_ ?_).push_self hN10 ?_ ?_).push_self hN11 ?_ ?_).push_self
    hN12 ?_ ?_ <;> omega

private theorem buildInstructionDecoder_preNodeOk {w : ℕ}
    {st : DagState WireExpr SubstExpr AugFamily} (hcap : 33 ≤ cap) (hOS : 6 ≤ outSteps)
    (hPS : 9 ≤ preSteps) (hIn : (st.buildInstructionDecoder w).1.InDag D)
    (hAll : AllPreNodesOk members D K st.nodes.length outSteps cap preSteps) :
    AllPreNodesOk members D K (st.buildInstructionDecoder w).1.nodes.length outSteps cap
        preSteps ∧
      PreNodeOk members D K outSteps cap (st.buildInstructionDecoder w).2 6 33 9 := by
  dsimp only [DagState.buildInstructionDecoder] at hIn ⊢
  peel_pushes hIn => [h1x, h2x, h3x, h4x, h5x]
  have hN1 : PreNodeOk members D K outSteps cap _ 1 32 1 :=
    (preNodeOk_leaf hD hB hK members outSteps cap h1x (by simp [Circuit.code]; omega)).mono
      le_rfl (by simp [Circuit.code]) le_rfl
  have hN2 := preNodeOk_idE hD hB hK members outSteps cap h2x (by omega)
  have hN3 := preNodeOk_comp_one hD hB hK h3x hN1 hN2 (by omega)
  have hN4 := preNodeOk_shiftE hD hB hK members outSteps cap h4x (by omega)
  have hN5 := preNodeOk_append hD hB hK h5x hN3 hN4 (by omega)
  refine ⟨?_, hN5.mono (by omega) le_rfl (by omega)⟩
  refine ((((hAll.push_self hN1 ?_ ?_).push_self hN2 ?_ ?_).push_self hN3 ?_ ?_).push_self
    hN4 ?_ ?_).push_self hN5 ?_ ?_ <;> omega

private theorem buildFetchRaw_preNodeOk {w ticks : ℕ} {L : ClockLeaves}
    {st : DagState WireExpr SubstExpr AugFamily}
    (hcap : max (max (4 * (pcBits L.progLen + 1 + (5 + (w + (w + w)))))
      (6 * (5 + (w + (w + w))) + 6)) 33 ≤ cap)
    (hOS : let d := batchLookupCircuit.depth ticks (pcBits L.progLen)
      37 * d * d + 78 * d + 43 ≤ outSteps)
    (hPS : let d := batchLookupCircuit.depth ticks (pcBits L.progLen)
      (103 * d * d + 225 * d) / 2 + 48 ≤ preSteps)
    (hIn : (st.buildFetchRaw w ticks L).1.InDag D)
    (hAll : AllPreNodesOk AugFamily.inputMembersBounded D K st.nodes.length outSteps cap
      preSteps) :
    let d := batchLookupCircuit.depth ticks (pcBits L.progLen)
    AllPreNodesOk AugFamily.inputMembersBounded D K (st.buildFetchRaw w ticks L).1.nodes.length
        outSteps cap preSteps ∧
      PreNodeOk AugFamily.inputMembersBounded D K outSteps cap (st.buildFetchRaw w ticks L).2
        (37 * d * d + 78 * d + 43) 33 ((103 * d * d + 225 * d) / 2 + 48) := by
  dsimp only [DagState.buildFetchRaw] at hIn hOS hPS ⊢
  peel_pushes hIn => [h3x, h4x]
  have hIn1 := ((PureBuilder.buildInstructionDecoder ..).extends _).inDag hIn
  obtain ⟨hA1, hNcl⟩ := buildCompactLookup_preNodeOk hD hB hK (by omega)
    (by omega) (by omega) hIn1 hAll
  obtain ⟨hA2, hNdec⟩ := buildInstructionDecoder_preNodeOk hD hB hK (by omega) (by omega)
    (by omega) hIn hA1
  have hN3 := preNodeOk_replicate hD hB hK h3x hNdec
  have hN4 := preNodeOk_comp_one hD hB hK h4x hN3 hNcl (by omega)
  exact ⟨(hA2.push_self hN3 (by omega) (by omega)).push_self hN4 (by omega) (by omega),
    hN4.mono (by omega) le_rfl (by omega)⟩

private theorem buildFetchRowsRaw_preNodeOk {w k ticks : ℕ} {L : ClockLeaves}
    {st : DagState WireExpr SubstExpr AugFamily}
    (hcap : max (max (4 * (pcBits L.progLen + 1 + (5 + (w + (w + w)))))
      (6 * (5 + (w + (w + w))) + 6)) (max 1 L.addrCode.2.length * 33) ≤ cap)
    (hOS : let d := batchLookupCircuit.depth ticks (pcBits L.progLen)
      37 * d * d + 78 * d + 48 ≤ outSteps)
    (hPS : let d := batchLookupCircuit.depth ticks (pcBits L.progLen)
      max 1 L.addrCode.2.length * ((103 * d * d + 225 * d) / 2 + 49) + 5 ≤ preSteps)
    (hIn : (st.buildFetchRowsRaw w k ticks L).1.InDag D)
    (hAll : AllPreNodesOk AugFamily.inputMembersBounded D K st.nodes.length outSteps cap
      preSteps) :
    let d := batchLookupCircuit.depth ticks (pcBits L.progLen)
    let res := st.buildFetchRowsRaw w k ticks L
    AllPreNodesOk AugFamily.inputMembersBounded D K res.1.nodes.length outSteps cap preSteps ∧
      PreNodeOk AugFamily.inputMembersBounded D K outSteps cap res.2 (37 * d * d + 78 * d + 48)
        (max 1 L.addrCode.2.length * 33)
        (max 1 L.addrCode.2.length * ((103 * d * d + 225 * d) / 2 + 49) + 5) := by
  dsimp only [DagState.buildFetchRowsRaw] at hIn hOS hPS ⊢
  have hBad : 1 ≤ max 1 L.addrCode.2.length := le_max_left _ _
  have hBadPS := Nat.le_mul_of_pos_left ((103 * batchLookupCircuit.depth ticks (pcBits L.progLen) *
    batchLookupCircuit.depth ticks (pcBits L.progLen) +
    225 * batchLookupCircuit.depth ticks (pcBits L.progLen)) / 2 + 49) hBad
  peel_pushes hIn => [h4x]
  have hIn2 := ((PureBuilder.buildFetchRaw ..).extends _).inDag hIn
  peel_pushes hIn2 => [h1x, h2x]
  have hN1 := preNodeOk_leaf_max1 hD hB hK AugFamily.inputMembersBounded outSteps cap h1x (by omega)
  have hN2 := preNodeOk_replicate hD hB hK h2x hN1
  obtain ⟨hA3, hNft⟩ := buildFetchRaw_preNodeOk hD hB hK (by omega)
    (by omega) (by omega) hIn
    ((hAll.push_self hN1 (by omega) (by omega)).push_self hN2 (by omega) (by omega))
  have hN4 := (preNodeOk_comp hD hB hK h4x hNft hN2 hBad (by omega)).mono le_rfl le_rfl
    (le_of_eq (by ring) : _ ≤ max 1 L.addrCode.2.length * ((103 *
      batchLookupCircuit.depth ticks (pcBits L.progLen) *
      batchLookupCircuit.depth ticks (pcBits L.progLen) +
      225 * batchLookupCircuit.depth ticks (pcBits L.progLen)) / 2 + 49) + 5)
  exact ⟨hA3.push_self hN4 (by omega) (by omega), hN4.mono (by omega) le_rfl le_rfl⟩

private theorem buildJointRaw_preNodeOk {r w : ℕ} {L : ClockLeaves}
    {st : DagState WireExpr SubstExpr AugFamily}
    (hcap : max 1 L.familyCode.2.length + max 1 L.aluCode.2.length ≤ cap) (hOS : 6 ≤ outSteps)
    (hPS : 9 ≤ preSteps) (hIn : (st.buildJointRaw r w L).1.InDag D)
    (hAll : AllPreNodesOk members D K st.nodes.length outSteps cap preSteps) :
    AllPreNodesOk members D K (st.buildJointRaw r w L).1.nodes.length outSteps cap preSteps ∧
      PreNodeOk members D K outSteps cap (st.buildJointRaw r w L).2 6
        (max 1 L.familyCode.2.length + max 1 L.aluCode.2.length) 9 := by
  dsimp only [DagState.buildJointRaw] at hIn ⊢
  peel_pushes hIn => [h1x, h2x, h3x, h4x, h5x]
  have hN1 := preNodeOk_leaf_max1 hD hB hK members outSteps cap h1x (by omega)
  have hN2 := preNodeOk_leaf_max1 hD hB hK members outSteps cap h2x (by omega)
  have hN3 := preNodeOk_idE hD hB hK members outSteps cap h3x (by omega)
  have hN4 := preNodeOk_comp_one hD hB hK h4x hN2 hN3 (by omega)
  have hN5 := preNodeOk_append hD hB hK h5x hN1 hN4 hcap
  refine ⟨?_, hN5.mono (by omega) le_rfl (by omega)⟩
  refine ((((hAll.push_self hN1 ?_ ?_).push_self hN2 ?_ ?_).push_self hN3 ?_ ?_).push_self
    hN4 ?_ ?_).push_self hN5 ?_ ?_ <;> omega

private theorem buildAfterFetch_preNodeOk {a q n t rom c osR Br psR osC Bc psC : ℕ}
    {st : DagState WireExpr SubstExpr AugFamily} (hn : 0 < n) (hBc : 1 ≤ Bc)
    (hRom : PreNodeOk members D K outSteps cap rom osR Br psR)
    (hC : PreNodeOk members D K outSteps cap c osC Bc psC)
    (hcap : (Br + 1) * (2 * (q + n) + 2) * Bc ≤ cap) (hOS : osC + osR + 12 ≤ outSteps)
    (hPS : psR + 2 * Br + (Br + 1) * (2 * (q + n) + 2) * (psC + 3) + 14 ≤ preSteps)
    (hIn : (st.buildAfterFetch a q n t rom c).1.InDag D)
    (hAll : AllPreNodesOk members D K st.nodes.length outSteps cap preSteps) :
    let res := st.buildAfterFetch a q n t rom c
    AllPreNodesOk members D K res.1.nodes.length outSteps cap preSteps ∧
      PreNodeOk members D K outSteps cap res.2 (osC + osR + 12)
        ((Br + 1) * (2 * (q + n) + 2) * Bc)
        (psR + 2 * Br + (Br + 1) * (2 * (q + n) + 2) * (psC + 3) + 14) := by
  dsimp only [DagState.buildAfterFetch] at hIn ⊢
  have hBmid : 1 ≤ (Br + 1) * (2 * (q + n) + 2) := Nat.mul_pos (by omega) (by omega)
  have h1 : Br + 1 ≤ (Br + 1) * (2 * (q + n) + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have h2 : 2 * (q + n) + 2 ≤ (Br + 1) * (2 * (q + n) + 2) := Nat.le_mul_of_pos_left _ (by omega)
  have h3 := Nat.le_mul_of_pos_right ((Br + 1) * (2 * (q + n) + 2)) hBc
  have h4 := Nat.le_mul_of_pos_left (psC + 3) hBmid
  peel_pushes hIn => [h1x, h2x, h3x, h4x, h5x, h6x, h7x, h8x]
  have hN1 := preNodeOk_idE hD hB hK members outSteps cap h1x (by omega)
  have hN2 := preNodeOk_comp_one hD hB hK h2x hRom hN1 (by omega)
  have hN3 := preNodeOk_shiftE hD hB hK members outSteps cap h3x (by omega)
  have hN4 := preNodeOk_append hD hB hK h4x hN2 hN3 (by omega)
  have hN5 := preNodeOk_rowPins hD hB hK members outSteps cap h5x hn (by omega)
  have hN6 := preNodeOk_comp hD hB hK h6x hN5 hN4 (by omega) (by omega)
  have hN7 := preNodeOk_replicate hD hB hK h7x hC
  have hN8 := (preNodeOk_comp hD hB hK h8x hN7 hN6 hBmid (by omega)).mono le_rfl le_rfl
    (le_of_eq (by ring) :
      _ ≤ psR + 2 * Br + (Br + 1) * (2 * (q + n) + 2) * (psC + 3) + 14)
  refine ⟨?_, hN8.mono (by omega) le_rfl le_rfl⟩
  refine (((((((hAll.push_self hN1 ?_ ?_).push_self hN2 ?_ ?_).push_self hN3 ?_ ?_).push_self
    hN4 ?_ ?_).push_self hN5 ?_ ?_).push_self hN6 ?_ ?_).push_self hN7 ?_ ?_).push_self
    hN8 ?_ ?_ <;> omega

private theorem buildActionClockRaw_preNodeOk {r w k t : ℕ} {L : ClockLeaves}
    {st : DagState WireExpr SubstExpr AugFamily}
    (hcap : max (4 * (pcBits L.progLen + 1 + (5 + (w + (w + w)))))
      (actionClockOutPreBound L r w) ≤ cap)
    (hIn : (st.buildActionClockRaw r w k t L).1.InDag D)
    (hAll : AllPreNodesOk AugFamily.inputMembersBounded D K st.nodes.length outSteps cap
      preSteps) :
    let d := batchLookupCircuit.depth t (pcBits L.progLen)
    let Bad := max 1 L.addrCode.2.length
    let Bpr := 1 + (w + 2) * (2 * (r * w + (w + 1)) + 2)
    let Bmid := (Bad * 33 + 1) * (2 * (aluWidth w + (r * w + (w + 1))) + 2)
    let ps := 2 * (2 * w + 30 + Bpr * (Bad * ((103 * d * d + 225 * d) / 2 + 115) + 12 * Bmid + 20))
      + 11
    let res := st.buildActionClockRaw r w k t L
    37 * d * d + 78 * d + 89 ≤ outSteps → ps ≤ preSteps →
      AllPreNodesOk AugFamily.inputMembersBounded D K res.1.nodes.length outSteps cap preSteps ∧
        PreNodeOk AugFamily.inputMembersBounded D K outSteps cap res.2 (37 * d * d + 78 * d + 89)
          (actionClockOutPreBound L r w) ps := by
  dsimp only [DagState.buildActionClockRaw] at hIn ⊢
  intro hOS hPS
  set d := batchLookupCircuit.depth t (pcBits L.progLen)
  set P := (103 * d * d + 225 * d) / 2
  set Bad := max 1 L.addrCode.2.length
  set Bpr := 1 + (w + 2) * (2 * (r * w + (w + 1)) + 2)
  set Bmid := (Bad * 33 + 1) * (2 * (aluWidth w + (r * w + (w + 1))) + 2) with hBmid'
  set Bjt := max 1 L.familyCode.2.length + max 1 L.aluCode.2.length
  set Bfa := Bmid * Bjt
  set psFa := Bad * (P + 115) + 12 * Bmid + 20 with hpsFa
  have hBact : actionClockOutPreBound L r w = 2 * (Bpr * Bfa) := rfl
  have hBad : 1 ≤ Bad := le_max_left _ _
  have hBpr : 1 ≤ Bpr := by omega
  have hBjt : 1 ≤ Bjt := by omega
  have hBmid : Bad * 33 + 1 ≤ Bmid := Nat.le_mul_of_pos_right _ (by omega)
  have hv : 6 * (5 + (w + (w + w))) + 6 ≤ Bmid := (Nat.mul_le_mul_right
    (2 * (aluWidth w + (r * w + (w + 1))) + 2) (show 34 ≤ Bad * 33 + 1 by omega)).trans' (by omega)
  have h1 : Bmid ≤ Bfa := Nat.le_mul_of_pos_right _ hBjt
  have h2 : Bjt ≤ Bfa := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : Bfa ≤ Bpr * Bfa := Nat.le_mul_of_pos_left _ hBpr
  have h4 : Bpr ≤ Bpr * Bfa := Nat.le_mul_of_pos_right _ (by omega)
  have h5 : psFa ≤ Bpr * psFa := Nat.le_mul_of_pos_left _ hBpr
  have h6 : Bad * (P + 49) + 66 * Bad = Bad * (P + 115) := by ring
  peel_pushes hIn => [h6x, h7x]
  have hIn4 := ((PureBuilder.buildAfterFetch ..).extends _).inDag hIn
  have hIn3 := ((PureBuilder.buildJointRaw ..).extends _).inDag hIn4
  have hIn2 := ((PureBuilder.buildFetchRowsRaw ..).extends _).inDag hIn3
  have hIn1 := ((PureBuilder.buildPrepare ..).extends _).inDag hIn2
  obtain ⟨hA1, hNsh⟩ := buildShiftRows_preNodeOk hD hB hK (by omega) (by omega) (by omega) hIn1
    hAll
  obtain ⟨hA2, hNpr⟩ := buildPrepare_preNodeOk hD hB hK (by omega) (by omega) (by omega)
    hIn2 hA1
  replace hNpr : PreNodeOk _ D K outSteps cap _ 13 Bpr (2 * w + 27) := hNpr
  obtain ⟨hA3, hNfr⟩ := buildFetchRowsRaw_preNodeOk hD hB hK (k := k) (by omega)
    (show 37 * d * d + 78 * d + 48 ≤ outSteps by omega)
    (show Bad * (P + 49) + 5 ≤ preSteps by omega) hIn3 hA2
  replace hNfr : PreNodeOk _ D K outSteps cap _ (37 * d * d + 78 * d + 48) (Bad * 33)
    (Bad * (P + 49) + 5) := hNfr
  obtain ⟨hA4, hNjt⟩ := buildJointRaw_preNodeOk hD hB hK (r := r) (w := w) (by omega) (by omega)
    (by omega) hIn4 hA3
  replace hNjt : PreNodeOk _ D K outSteps cap _ 6 Bjt 9 := hNjt
  obtain ⟨hA5, hNfa⟩ := buildAfterFetch_preNodeOk hD hB hK (a := 2 * k) (q := aluWidth w)
    (n := r * w + (w + 1)) (t := t) (by omega) hBjt hNfr hNjt
    (show Bfa ≤ cap by omega) (by omega)
    (show Bad * (P + 49) + 5 + 2 * (Bad * 33) + Bmid * (9 + 3) + 14 ≤ preSteps by omega)
    hIn hA4
  have hN6 : PreNodeOk _ D K outSteps cap _ (37 * d * d + 78 * d + 81) (Bpr * Bfa)
      (2 * w + 29 + Bpr * psFa) :=
    (preNodeOk_comp hD hB hK h6x hNfa hNpr hBpr (show Bpr * Bfa ≤ cap by omega)).mono
      (by omega) le_rfl (le_of_eq (by rw [hpsFa, hBmid']; ring))
  have hN7 := preNodeOk_comp hD hB hK h7x hN6 hNsh (by decide) (by omega)
  exact ⟨(hA5.push_self hN6 (by omega) (by omega)).push_self hN7 (by omega) (by omega),
    hN7.mono (by omega) hBact.ge (by omega)⟩

/-! ### Row inputs, comparisons and event output -/

private theorem buildJoin_preNodeOk {n t a b l r osL Bl psL osR Br psR : ℕ}
    {st : DagState WireExpr SubstExpr AugFamily} (hb : 0 < b) (hBlr : 1 ≤ Bl + Br)
    (hL : PreNodeOk members D K outSteps cap l osL Bl psL)
    (hR : PreNodeOk members D K outSteps cap r osR Br psR)
    (hcap : (Bl + Br) * (2 * (a + b) + 2) ≤ cap) (hOS : max osL osR + 5 ≤ outSteps)
    (hPS : psL + psR + 2 * (Bl + Br) + 5 ≤ preSteps)
    (hIn : (st.buildJoin n t a b l r).1.InDag D)
    (hAll : AllPreNodesOk members D K st.nodes.length outSteps cap preSteps) :
    AllPreNodesOk members D K (st.buildJoin n t a b l r).1.nodes.length outSteps cap preSteps ∧
      PreNodeOk members D K outSteps cap (st.buildJoin n t a b l r).2 (max osL osR + 5)
        ((Bl + Br) * (2 * (a + b) + 2)) (psL + psR + 2 * (Bl + Br) + 5) := by
  dsimp only [DagState.buildJoin] at hIn ⊢
  have h1 := Nat.le_mul_of_pos_right (Bl + Br) (show 0 < 2 * (a + b) + 2 by omega)
  have h2 := Nat.le_mul_of_pos_left (2 * (a + b) + 2) hBlr
  peel_pushes hIn => [h1x, h2x, h3x]
  have hN1 := preNodeOk_append hD hB hK h1x hL hR (by omega)
  have hN2 := preNodeOk_rowPins hD hB hK members outSteps cap h2x hb (by omega)
  have hN3 := preNodeOk_comp hD hB hK h3x hN2 hN1 hBlr hcap
  refine ⟨?_, hN3.mono (by omega) le_rfl (by omega)⟩
  refine ((hAll.push_self hN1 ?_ ?_).push_self hN2 ?_ ?_).push_self hN3 ?_ ?_ <;> omega

private theorem buildRowAux_preNodeOk {Dw S t : ℕ} {st : DagState WireExpr SubstExpr AugFamily}
    (hS : 0 < S)
    (hcap : (2 + 2 * (2 * (Dw + S) + 2)) * (2 * (Dw + (Dw + S)) + 2) ≤ cap)
    (hOS : 14 ≤ outSteps) (hPS : 2 * (2 * (2 * (Dw + S) + 2)) + 39 ≤ preSteps)
    (hIn : (st.buildRowAux Dw S t).1.InDag D)
    (hAll : AllPreNodesOk members D K st.nodes.length outSteps cap preSteps) :
    AllPreNodesOk members D K (st.buildRowAux Dw S t).1.nodes.length outSteps cap preSteps ∧
      PreNodeOk members D K outSteps cap (st.buildRowAux Dw S t).2 14
        ((2 + 2 * (2 * (Dw + S) + 2)) * (2 * (Dw + (Dw + S)) + 2))
        (2 * (2 * (2 * (Dw + S) + 2)) + 39) := by
  dsimp only [DagState.buildRowAux] at hIn ⊢
  have h1 := Nat.le_mul_of_pos_right (2 + 2 * (2 * (Dw + S) + 2))
    (show 0 < 2 * (Dw + (Dw + S)) + 2 by omega)
  have hIn8 := ((PureBuilder.buildJoin ..).extends _).inDag hIn
  have hIn7 := ((PureBuilder.buildJoin ..).extends _).inDag hIn8
  peel_pushes hIn7 => [h2x, h3x, h4x, h5x, h6x, h7x]
  obtain ⟨hA1, hNsh⟩ := buildShiftRows_preNodeOk hD hB hK (by omega) (by omega) (by omega) hIn7
    hAll
  have hN2 := preNodeOk_idE hD hB hK members outSteps cap h2x (by omega)
  have hN3 := (preNodeOk_comp hD hB hK h3x hN2 hNsh (by decide) (by omega)).mono le_rfl
    (Nat.mul_one 2).le le_rfl
  have hN4 := preNodeOk_shiftE hD hB hK members outSteps cap h4x (by omega)
  have hN5 := preNodeOk_idE hD hB hK members outSteps cap h5x (by omega)
  have hN6 := preNodeOk_comp_one hD hB hK h6x hN4 hN5 (by omega)
  have hN7 := preNodeOk_shiftE hD hB hK members outSteps cap h7x (by omega)
  obtain ⟨hA8, hNns⟩ := buildJoin_preNodeOk hD hB hK hS (by omega) hN6 hN7 (by omega)
    (by omega) (by omega) hIn8
    (((((((hA1.push_self hN2 (by omega) (by omega)).push_self hN3 (by omega) (by omega)).push_self
      hN4 (by omega) (by omega)).push_self hN5 (by omega) (by omega)).push_self hN6 (by omega)
      (by omega)).push_self hN7 (by omega) (by omega)))
  obtain ⟨hA9, hN9⟩ := buildJoin_preNodeOk hD hB hK (a := Dw) (b := Dw + S) (by omega)
    (by omega) hN3 hNns (by omega) (by omega) (by omega) hIn hA8
  exact ⟨hA9, hN9.mono (by omega) (le_of_eq (by ring)) (by omega)⟩

private theorem buildComparisonBankRaw_preNodeOk {r w k : ℕ} {L : ClockLeaves}
    {st : DagState WireExpr SubstExpr AugFamily}
    (hcap : max 1 L.allInputsCode.2.length *
      (max 1 L.selCode.2.length * max 1 L.cmpCode.2.length) ≤ cap) (hOS : 9 ≤ outSteps)
    (hPS : max 1 L.allInputsCode.2.length * (2 * max 1 L.selCode.2.length + 6) + 3 ≤ preSteps)
    (hIn : (st.buildComparisonBankRaw r w k L).1.InDag D)
    (hAll : AllPreNodesOk members D K st.nodes.length outSteps cap preSteps) :
    let res := st.buildComparisonBankRaw r w k L
    AllPreNodesOk members D K res.1.nodes.length outSteps cap preSteps ∧
      PreNodeOk members D K outSteps cap res.2 9
        (max 1 L.allInputsCode.2.length * (max 1 L.selCode.2.length * max 1 L.cmpCode.2.length))
        (max 1 L.allInputsCode.2.length * (2 * max 1 L.selCode.2.length + 6) + 3) := by
  dsimp only [DagState.buildComparisonBankRaw] at hIn ⊢
  have hBall : 1 ≤ max 1 L.allInputsCode.2.length := le_max_left _ _
  have hBsel : 1 ≤ max 1 L.selCode.2.length := le_max_left _ _
  have hBcmp : 1 ≤ max 1 L.cmpCode.2.length := le_max_left _ _
  have h1 := Nat.le_mul_of_pos_right (max 1 L.selCode.2.length) hBcmp
  have h2 := Nat.le_mul_of_pos_left (max 1 L.cmpCode.2.length) hBsel
  have h3 := Nat.le_mul_of_pos_left (max 1 L.selCode.2.length * max 1 L.cmpCode.2.length) hBall
  have h4 := Nat.le_mul_of_pos_right (max 1 L.allInputsCode.2.length) (Nat.mul_pos hBsel hBcmp)
  have h5 := Nat.le_mul_of_pos_left (2 * max 1 L.selCode.2.length + 6) hBall
  peel_pushes hIn => [h1x, h2x, h3x, h4x, h5x, h6x]
  have hN1 := preNodeOk_leaf_max1 hD hB hK members outSteps cap h1x (by omega)
  have hN2 := preNodeOk_leaf_max1 hD hB hK members outSteps cap h2x (by omega)
  have hN3 := preNodeOk_leaf_max1 hD hB hK members outSteps cap h3x (by omega)
  have hN4 := preNodeOk_comp hD hB hK h4x hN3 hN2 hBsel (by omega)
  have hN5 := preNodeOk_replicate hD hB hK h5x hN4
  have hN6 := (preNodeOk_comp hD hB hK h6x hN5 hN1 hBall hcap).mono le_rfl le_rfl
    (le_of_eq (by ring) :
      _ ≤ max 1 L.allInputsCode.2.length * (2 * max 1 L.selCode.2.length + 6) + 3)
  refine ⟨?_, hN6.mono (by omega) le_rfl le_rfl⟩
  refine (((((hAll.push_self hN1 ?_ ?_).push_self hN2 ?_ ?_).push_self hN3 ?_ ?_).push_self
    hN4 ?_ ?_).push_self hN5 ?_ ?_).push_self hN6 ?_ ?_ <;> omega

private theorem buildEmitRowRaw_preNodeOk {r w k : ℕ} {L : ClockLeaves}
    {st : DagState WireExpr SubstExpr AugFamily} (hcap : 2 * max 1 L.emitCode.2.length ≤ cap)
    (hOS : 4 ≤ outSteps) (hPS : 7 ≤ preSteps) (hIn : (st.buildEmitRowRaw r w k L).1.InDag D)
    (hAll : AllPreNodesOk members D K st.nodes.length outSteps cap preSteps) :
    AllPreNodesOk members D K (st.buildEmitRowRaw r w k L).1.nodes.length outSteps cap
        preSteps ∧
      PreNodeOk members D K outSteps cap (st.buildEmitRowRaw r w k L).2 4
        (2 * max 1 L.emitCode.2.length) 7 := by
  dsimp only [DagState.buildEmitRowRaw] at hIn ⊢
  peel_pushes hIn => [h1x, h2x, h3x]
  have hN1 := preNodeOk_wire_le hD hB hK members outSteps cap h1x
    (DagWires.nondeg_emitterPinsExpr r w k) (DagWires.fanout_emitterPinsExpr r w k).le (by omega)
  have hN2 := preNodeOk_leaf_max1 hD hB hK members outSteps cap h2x (by omega)
  have hN3 := preNodeOk_comp hD hB hK h3x hN2 hN1 (by decide) hcap
  refine ⟨?_, hN3.mono (by omega) le_rfl (by omega)⟩
  refine ((hAll.push_self hN1 ?_ ?_).push_self hN2 ?_ ?_).push_self hN3 ?_ ?_ <;> omega

/-! ### The event circuitry -/

/-- **The event circuitry of a clock.** Let `D` have its children before their parents and bounded
wires, let `K` be a valid cache for it, and let every node of the state `st` meet the global budgets
`outSteps` and `preSteps` of the machine with the query `AugFamily.inputMembersBounded`. Let
`d = batchLookupCircuit.depth t (pcBits L.progLen)` be the sorting depth of the instruction lookup,
and let the state after `DagState.buildEventCircuitryRaw` sit in `D`. If `cap` is at least
`4 * (pcBits L.progLen + 1 + (5 + (w + (w + w))))`, the fanout bound of the sorter wirings of the
instruction lookup, and `eventCircuitryOutPreBound L r w k`, and the global budgets are at least
`37 * d * d + 78 * d + 109` and the machine budget `eventCircuitryPreSteps L r w k t`, every
appended node meets them, and the event circuitry has these budgets and output bound
`eventCircuitryOutPreBound L r w k`. -/
theorem buildEventCircuitryRaw_preNodeOk {r w k t : ℕ} {L : ClockLeaves}
    {st : DagState WireExpr SubstExpr AugFamily}
    (hcap : max (4 * (pcBits L.progLen + 1 + (5 + (w + (w + w)))))
      (eventCircuitryOutPreBound L r w k) ≤ cap)
    (hIn : (st.buildEventCircuitryRaw r w k t L).1.InDag D)
    (hAll : AllPreNodesOk AugFamily.inputMembersBounded D K st.nodes.length outSteps cap
      preSteps) :
    let d := batchLookupCircuit.depth t (pcBits L.progLen)
    let res := st.buildEventCircuitryRaw r w k t L
    37 * d * d + 78 * d + 109 ≤ outSteps → eventCircuitryPreSteps L r w k t ≤ preSteps →
      AllPreNodesOk AugFamily.inputMembersBounded D K res.1.nodes.length outSteps cap preSteps ∧
        PreNodeOk AugFamily.inputMembersBounded D K outSteps cap res.2
          (37 * d * d + 78 * d + 109) (eventCircuitryOutPreBound L r w k)
          (eventCircuitryPreSteps L r w k t) := by
  dsimp only [DagState.buildEventCircuitryRaw, eventCircuitryPreSteps] at hIn ⊢
  intro hOS hPS
  set d := batchLookupCircuit.depth t (pcBits L.progLen)
  set P := (103 * d * d + 225 * d) / 2
  set Bad := max 1 L.addrCode.2.length
  set Bpr := 1 + (w + 2) * (2 * (r * w + (w + 1)) + 2)
  set Bmid := (Bad * 33 + 1) * (2 * (aluWidth w + (r * w + (w + 1))) + 2)
  set psFa := Bad * (P + 115) + 12 * Bmid + 20
  set Bact := actionClockOutPreBound L r w
  set Dw := OutputBuses.rowWidth r k
  set Bns := 2 * (2 * (Dw + (w + 1)) + 2)
  set Baux := (2 + Bns) * (2 * (Dw + (Dw + (w + 1))) + 2)
  set Bjoin := (Bact + Baux) * (2 * (OutputBuses.actionWidth r w + (Dw + (Dw + (w + 1)))) + 2)
  set Ball := max 1 L.allInputsCode.2.length
  set Bsel := max 1 L.selCode.2.length
  set Bcb := Ball * (Bsel * max 1 L.cmpCode.2.length)
  set Bem := 2 * max 1 L.emitCode.2.length
  have hBec : eventCircuitryOutPreBound L r w k = Bjoin * (Bcb + Bem) := rfl
  have hBact : 1 ≤ Bact := actionClockOutPreBound_pos L r w
  have hBjoin : 1 ≤ Bjoin := Nat.mul_pos (by omega) (by omega)
  have h1 : Bact + Baux ≤ Bjoin := Nat.le_mul_of_pos_right _ (by omega)
  have h2 : Bjoin ≤ Bjoin * (Bcb + Bem) := Nat.le_mul_of_pos_right _ (by omega)
  have h3 : Bcb + Bem ≤ Bjoin * (Bcb + Bem) := Nat.le_mul_of_pos_left _ hBjoin
  have h4 := Nat.le_mul_of_pos_left (Ball * (2 * Bsel + 6) + 18) hBjoin
  peel_pushes hIn => [h7x, h8x, h9x]
  have hIn5 := ((PureBuilder.buildEmitRowRaw ..).extends _).inDag hIn
  peel_pushes hIn5 => [h5x]
  have hIn3 := ((PureBuilder.buildComparisonBankRaw ..).extends _).inDag hIn5
  have hIn2 := ((PureBuilder.buildJoin ..).extends _).inDag hIn3
  have hIn1 := ((PureBuilder.buildRowAux ..).extends _).inDag hIn2
  obtain ⟨hA1, hNact⟩ := buildActionClockRaw_preNodeOk hD hB hK (by omega) hIn1 hAll
    (show 37 * d * d + 78 * d + 89 ≤ outSteps by omega)
    (show 2 * (2 * w + 30 + Bpr * psFa) + 11 ≤ preSteps by omega)
  replace hNact : PreNodeOk _ D K outSteps cap _ (37 * d * d + 78 * d + 89) Bact
    (2 * (2 * w + 30 + Bpr * psFa) + 11) := hNact
  obtain ⟨hA2, hNaux⟩ := buildRowAux_preNodeOk hD hB hK (Dw := Dw) (S := w + 1) (t := t)
    (by omega) (show Baux ≤ cap by omega) (by omega) (by omega) hIn2 hA1
  replace hNaux : PreNodeOk _ D K outSteps cap _ 14 Baux (2 * Bns + 39) := hNaux
  obtain ⟨hA3, hNj⟩ := buildJoin_preNodeOk hD hB hK (a := OutputBuses.actionWidth r w)
    (b := Dw + (Dw + (w + 1))) (by omega) (by omega) hNact
    hNaux (show Bjoin ≤ cap by omega) (by omega) (by omega) hIn3 hA2
  replace hNj : PreNodeOk _ D K outSteps cap _ (37 * d * d + 78 * d + 94) Bjoin
    (2 * (2 * w + 30 + Bpr * psFa) + 11 + 2 * Bns + 39 + 2 * (Bact + Baux) + 5) :=
    hNj.mono (by omega) le_rfl le_rfl
  obtain ⟨hA4, hNcb⟩ := buildComparisonBankRaw_preNodeOk hD hB hK (r := r) (w := w) (k := k)
    (L := L) (show Bcb ≤ cap by omega) (by omega)
    (show Ball * (2 * Bsel + 6) + 3 ≤ preSteps by omega) hIn5 hA3
  replace hNcb : PreNodeOk _ D K outSteps cap _ 9 Bcb (Ball * (2 * Bsel + 6) + 3) := hNcb
  have hN5 := preNodeOk_replicate hD hB hK h5x hNcb
  obtain ⟨hA6, hNem⟩ := buildEmitRowRaw_preNodeOk hD hB hK (by omega) (by omega) (by omega) hIn
    (hA4.push_self hN5 (by omega) (by omega))
  replace hNem : PreNodeOk _ D K outSteps cap _ 4 Bem 7 := hNem
  have hN7 := preNodeOk_replicate hD hB hK h7x hNem
  have hN8 := preNodeOk_append hD hB hK h8x hN5 hN7 (by omega)
  have hN9 := (preNodeOk_comp hD hB hK h9x hN8 hNj hBjoin (by omega)).mono le_rfl le_rfl
    (le_of_eq (by ring) : _ ≤ 2 * (2 * w + 30 + Bpr * psFa) + 2 * (Bns + Bact + Baux) +
      Bjoin * (Ball * (2 * Bsel + 6) + 18) + 57)
  exact ⟨((hA6.push_self hN7 (by omega) (by omega)).push_self hN8 (by omega) (by omega)).push_self
    hN9 (by omega) (by omega), hN9.mono (by omega) hBec.ge (by omega)⟩

end Builders

end Cslib.Circuits.Boolean
