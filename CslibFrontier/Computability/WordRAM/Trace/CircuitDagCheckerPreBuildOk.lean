/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPreBuildOk
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagChecker
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagEncoding

/-!
# Step budgets of the output-preimage machine in the lookup and the memory checkers

`CircuitDagPreBuildOk` bundles, at one node of a circuit DAG, the budgets of the output descent
`dagOutSteps`, of the answers of `Dag.outPreimagesDesc` and of the output-preimage machine
(`PreNodeOk`), and carries them through the traced bitonic sorters. This file carries them through
the builders of the augmented public circuit that sit on those sorters: the broadcast and the value
routing of `CircuitDagBroadcast`, the instruction lookup `DagState.buildCompactLookup`, the memory
checker `DagState.buildTraceCheck`, the sliced advice checker, the augmented writer's checker and
the memory check `DagState.buildCheckMemorySlice` on a slice of the advice.

Each builder lemma extends `AllPreNodesOk` over the nodes that the builder appends, and gives
`PreNodeOk` at the node it returns. The output-descent budgets are quadratic in the sorting depth.
The machine budgets are quadratic in it at the sorters and their reversal, and constant above the
balanced tree of row checks, which is marked in `Dag.allGates`. The substitution nodes are covered
by `preNodeOk_subst`, so the length cap must be at least their `SubstExpr.candFanout`.

The broadcast appends `pi` nodes, where the machine queries `members`. The lemmas through it fix
`members` to the bounded query `AugFamily.inputMembersBounded`, which agrees with
`DagCodeFamilyPrev.inputMembers` on the broadcast families (`AugFamily.inputMembersBounded_eq`).
The checkers append no `pi` node, so their lemmas hold for every query.

## Main results

* `buildCompactLookup_preNodeOk`: the instruction lookup of sorting depth `d` has budgets
  `37 * d * d + 78 * d + 33`, `1` and `(103 * d * d + 225 * d) / 2 + 34`.
* `buildAugmentedWriterCheck_preNodeOk`: the augmented writer's checker of sorting depth `k` is
  marked in `Dag.allGates` and has budgets `25 * k * k + 54 * k + 28`, `1` and `5`.
* `buildCheckMemorySlice_preNodeOk`: the memory check of sorting depth `d` on clock outputs with
  budgets `osOut`, `Bout` and `psOut` has budgets `osOut + 25 * d * d + 54 * d + 29`, `Bout * 2`
  and `psOut + Bout * 9 + 2`.
-/

public section

namespace Cslib.Circuits.Boolean

open BitonicSort (arity)
open WireExpr (idE)
open WordRAM.RegisterTrace WordRAM.RegisterTrace.Compiler
open scoped DagState

variable {D : Dag WireExpr SubstExpr AugFamily} {K : DagCache}
  {members : AugFamily → ℕ → ℕ → ℕ → List ℕ}

/-! ### Fanouts of the substitutions -/

private theorem candFanout_compactLookupSubstExpr (w ticks progLen : ℕ)
    (opcodes argsA argsB argsC : List ℕ) :
    (DagWires.compactLookupSubstExpr w ticks progLen opcodes argsA argsB argsC).candFanout ≤
      pcBits progLen + 1 + (5 + (w + (w + w))) + 11 := by
  unfold DagWires.compactLookupSubstExpr; dsimp only
  by_cases hk : pcBits progLen = 0 <;>
    simp [hk, SubstExpr.candFanout, WireExpr.fanout]

private theorem candFanout_adviceSubstSliceExpr (a w adviceLen n base : ℕ)
    (addrs vals : List ℕ) :
    (DagWires.adviceSubstSliceExpr a w adviceLen n base addrs vals).candFanout ≤
      20 * ((a + Nat.clog 2 (adviceLen + n)) + ((a + (w + w)) + 1)) + 10 := by
  simp only [DagWires.adviceSubstSliceExpr, DagWires.advicePrefixExpr, DagWires.recordExpr,
    SubstExpr.candFanout, WireExpr.fanout]
  split_ifs <;> omega

private theorem candFanout_readTraceExpr (a w u base : ℕ) :
    (DagWires.readTraceExpr a w u base).candFanout ≤ ((a + (w + 1)) + 1) + 4 := by
  simp only [DagWires.readTraceExpr, SubstExpr.candFanout, WireExpr.fanout]
  split_ifs <;> omega

private theorem candFanout_commandExpr (a w d u : ℕ) (src : WireExpr) :
    (DagWires.commandExpr a w d u src).candFanout ≤ ((a + (w + 1)) + 1) + 5 := by
  simp only [DagWires.commandExpr, SubstExpr.candFanout, WireExpr.fanout]
  split_ifs <;> omega

section Builders

variable (hD : D.ChildrenEarlier) (hB : D.WiresBounded) (hK : K.Valid D)
  {outSteps cap preSteps : ℕ}
include hD hB hK

/-! ### The broadcast, the value routing and the instruction lookup -/

private theorem buildBroadcast_preNodeOk {count k width : ℕ}
    {st : DagState WireExpr SubstExpr AugFamily} (hcnt : 0 < count)
    (hcap : max (2 * width + 1) (k + width + 3) ≤ cap) (hOS : 16 ≤ outSteps)
    (hPS : 15 ≤ preSteps) (hIn : (st.buildBroadcast count k width).1.InDag D)
    (hAll : AllPreNodesOk AugFamily.inputMembersBounded D K st.nodes.length outSteps cap
      preSteps) :
    AllPreNodesOk AugFamily.inputMembersBounded D K
        (st.buildBroadcast count k width).1.nodes.length outSteps cap preSteps ∧
      PreNodeOk AugFamily.inputMembersBounded D K outSteps cap
        (st.buildBroadcast count k width).2 16 1 15 := by
  have hOut := (Dag.buildBroadcast_outPreBound_argPrevOk hD hB hK (budget := 0) hIn).1
  dsimp only [DagState.buildBroadcast] at hIn hOut ⊢
  peel_pushes hIn => [h1x, h2x, h3x, h4x, h5x, h6x, h7x, h8x, h9x, h10x, h11x, h12x]
  have hN1 := preNodeOk_pi hD hB hK AugFamily.inputMembersBounded outSteps cap h1x
    (fun _ _ => AugFamily.inputMembersBounded_eq ⟨by omega, le_rfl, le_rfl⟩)
    (Dag.outPreBound_pi_allGates_one h1x (by simp [DagCodeFamilyGates.outputsAllGates])
      fun t _ => by simp [DagCodeFamily.member, AugFamily.memberCode]) (by omega)
  have hN2 := preNodeOk_pi hD hB hK AugFamily.inputMembersBounded outSteps cap h2x
    (fun _ _ => AugFamily.inputMembersBounded_eq le_rfl)
    (Dag.outPreBound_pi_allGates_one h2x (by simp [DagCodeFamilyGates.outputsAllGates])
      fun t _ => by simp [DagCodeFamily.member, AugFamily.memberCode]; split_ifs <;> simp)
    (by omega)
  have hN3 := preNodeOk_append hD hB hK h3x hN1 hN2 (by omega)
  have hN4 := preNodeOk_propagate hD hB hK AugFamily.inputMembersBounded outSteps cap h4x (by omega)
  have hN5 := preNodeOk_replicate hD hB hK h5x hN4
  have hN6 := preNodeOk_wire hD hB hK AugFamily.inputMembersBounded outSteps cap h6x
    (DagBroadcast.nondeg_scansWireExpr count width width)
    ((DagBroadcast.fanout_scansWireExpr count width width).trans (by omega))
  have hAGrep := Dag.allGates_replicate hD h5x (Dag.allGates_propagate hD h4x)
  have hN7 := preNodeOk_comp_allGates hD hB hK h7x hAGrep hN5 hN6.outS
  have hN8 := preNodeOk_comp_allGates hD hB hK h8x (Dag.allGates_comp_left hD h7x hAGrep) hN7
    hN3.outS
  have hN9 := preNodeOk_idE hD hB hK AugFamily.inputMembersBounded outSteps cap h9x (by omega)
  have hN10 := preNodeOk_append hD hB hK h10x hN9 hN8 (by omega)
  have hN11 := preNodeOk_wire hD hB hK AugFamily.inputMembersBounded outSteps cap h11x
    (DagBroadcast.nondeg_broadcastOutputExpr count (k + 1) width)
    ((DagBroadcast.fanout_broadcastOutputExpr count (k + 1) width).trans (by omega))
  have hN12 := preNodeOk_comp_of_out hD hB hK h12x hN11.outS hN11.exec hN10 hOut.length_le
    (by omega)
  refine ⟨?_, hN12.mono (by omega) le_rfl (by omega)⟩
  refine (((((((((((hAll.push_self hN1 ?_ ?_).push_self hN2 ?_ ?_).push_self hN3 ?_ ?_).push_self
    hN4 ?_ ?_).push_self hN5 ?_ ?_).push_self hN6 ?_ ?_).push_self hN7 ?_ ?_).push_self
    hN8 ?_ ?_).push_self hN9 ?_ ?_).push_self hN10 ?_ ?_).push_self hN11 ?_ ?_).push_self
    hN12 ?_ ?_ <;> omega

private theorem buildRouteValues_preNodeOk {k d width : ℕ}
    {st : DagState WireExpr SubstExpr AugFamily}
    (hcap : max (4 * (k + 1 + width)) (6 * width + 6) ≤ cap)
    (hOS : 37 * d * d + 78 * d + 27 ≤ outSteps)
    (hPS : (103 * d * d + 225 * d) / 2 + 29 ≤ preSteps)
    (hIn : (st.buildRouteValues k d width).1.InDag D)
    (hAll : AllPreNodesOk AugFamily.inputMembersBounded D K st.nodes.length outSteps cap
      preSteps) :
    AllPreNodesOk AugFamily.inputMembersBounded D K
        (st.buildRouteValues k d width).1.nodes.length outSteps cap preSteps ∧
      PreNodeOk AugFamily.inputMembersBounded D K outSteps cap (st.buildRouteValues k d width).2
        (37 * d * d + 78 * d + 27) 1 ((103 * d * d + 225 * d) / 2 + 29) := by
  dsimp only [DagState.buildRouteValues] at hIn ⊢
  peel_pushes hIn => [h9x]
  have hIn7 := ((PureBuilder.buildUnsort ..).extends _).inDag hIn
  peel_pushes hIn7 => [h3x, h4x, h5x, h6x, h7x]
  have hIn1 := ((PureBuilder.buildBroadcast ..).extends _).inDag hIn7
  have hsq : 37 * d * d = 25 * d * d + 12 * d * d := by ring
  have hsq' : 103 * d * d = 33 * d * d + 2 * (35 * d * d) := by ring
  obtain ⟨hA1, hNsrt⟩ := buildSortTrace_preNodeOk hD hB hK (d := d) (by omega) (by omega)
    (by omega) hIn1 hAll
  obtain ⟨hA2, hNbc⟩ := buildBroadcast_preNodeOk hD hB hK (count := arity d) (k := k)
    (width := width) (by rw [BitonicSort.arity_eq_two_pow]; exact Nat.two_pow_pos d) (by omega)
    (by omega) (by omega) hIn7 hA1
  have hN3 := preNodeOk_wire_inj hD hB hK AugFamily.inputMembersBounded outSteps cap h3x
    (DagBroadcast.nondeg_answerWiringExpr (k + 1) width)
    ((DagBroadcast.fanout_answerWiringExpr (k + 1) width).trans (by omega))
    fun _ _ _ _ heq => (DagBroadcast.strictMono_answerWiringExpr (k + 1) width).injective heq
  have hN4 := preNodeOk_comp_one hD hB hK h4x hN3 hNbc (by omega)
  have hN5 := preNodeOk_idE hD hB hK AugFamily.inputMembersBounded outSteps cap h5x (by omega)
  have hN6 := (preNodeOk_parallel hD hB hK h6x hN5 hN4).mono le_rfl (max_self 1).le le_rfl
  have hN7 := preNodeOk_comp_one hD hB hK h7x hN6 hNsrt (by omega)
  obtain ⟨hA8, hNus⟩ := buildUnsort_preNodeOk hD hB hK (width := width) (d := d) (by omega)
    (by omega) (by omega) hIn
    ((((((hA2.push_self hN3 (by omega) (by omega)).push_self hN4 (by omega) (by omega)).push_self
      hN5 (by omega) (by omega)).push_self hN6 (by omega) (by omega)).push_self hN7 (by omega)
      (by omega)))
  have hN9 := preNodeOk_comp_one hD hB hK h9x hNus hN7 (by omega)
  exact ⟨hA8.push_self hN9 (by omega) (by omega), hN9.mono (by omega) le_rfl (by omega)⟩

/-- **The instruction lookup.** Let `D` have its children before their parents and bounded wires,
let `K` be a valid cache for it, and let every node of the state `st` meet the global budgets
`outSteps` and `preSteps` of the machine with the query `AugFamily.inputMembersBounded`. Let
`k = pcBits progLen`, `v = 5 + (w + (w + w))`, and let `d = batchLookupCircuit.depth ticks k` be
the sorting depth. If the state after
`DagState.buildCompactLookup` sits in `D`, `max (4 * (k + 1 + v)) (6 * v + 6) ≤ cap`, and the
global budgets are at least `37 * d * d + 78 * d + 33` and `(103 * d * d + 225 * d) / 2 + 34`,
every appended node meets them, and the lookup has these budgets and answers of at most one
output. -/
theorem buildCompactLookup_preNodeOk {w ticks progLen : ℕ} {opcodes argsA argsB argsC : List ℕ}
    {st : DagState WireExpr SubstExpr AugFamily}
    (hcap : max (4 * (pcBits progLen + 1 + (5 + (w + (w + w))))) (6 * (5 + (w + (w + w))) + 6) ≤
      cap)
    (hOS : let d := batchLookupCircuit.depth ticks (pcBits progLen)
      37 * d * d + 78 * d + 33 ≤ outSteps)
    (hPS : let d := batchLookupCircuit.depth ticks (pcBits progLen)
      (103 * d * d + 225 * d) / 2 + 34 ≤ preSteps)
    (hIn : (st.buildCompactLookup w ticks progLen opcodes argsA argsB argsC).1.InDag D)
    (hAll : AllPreNodesOk AugFamily.inputMembersBounded D K st.nodes.length outSteps cap
      preSteps) :
    let d := batchLookupCircuit.depth ticks (pcBits progLen)
    let res := st.buildCompactLookup w ticks progLen opcodes argsA argsB argsC
    AllPreNodesOk AugFamily.inputMembersBounded D K res.1.nodes.length outSteps cap preSteps ∧
      PreNodeOk AugFamily.inputMembersBounded D K outSteps cap res.2
        (37 * d * d + 78 * d + 33) 1 ((103 * d * d + 225 * d) / 2 + 34) := by
  dsimp only [DagState.buildCompactLookup] at hIn hOS hPS ⊢
  set k := pcBits progLen
  set v := 5 + (w + (w + w))
  set d := batchLookupCircuit.depth ticks k with hdd
  peel_pushes hIn => [h3x, h4x, h5x]
  have hIn1 := ((PureBuilder.buildRouteValues ..).extends _).inDag hIn
  peel_pushes hIn1 => [h1x]
  have hN1 := preNodeOk_subst hD hB hK AugFamily.inputMembersBounded outSteps cap h1x
    (DagWires.nondeg_compactLookupSubstExpr w ticks progLen opcodes argsA argsB argsC)
    ((candFanout_compactLookupSubstExpr w ticks progLen opcodes argsA argsB argsC).trans
      (by omega))
  obtain ⟨hA2, hNrt⟩ := buildRouteValues_preNodeOk hD hB hK (k := k) (d := d) (width := v)
    (by omega) (by omega) (by omega) hIn (hAll.push_self hN1 (by omega) (by omega))
  have hN4 := preNodeOk_idE hD hB hK AugFamily.inputMembersBounded outSteps cap h4x (by omega)
  rcases Nat.eq_zero_or_pos d with hd | hd
  · -- At depth zero there are no requests, so the substitution has no inputs and the final
    -- wiring no outputs.
    have hpad := batchLookupCircuit.add_padding_eq_arity ticks k
    rw [← hdd, hd, BitonicSort.arity_eq_two_pow, pow_zero] at hpad
    have ht : ticks = 0 := by have := Nat.one_le_two_pow (n := k); omega
    rw [ht, zero_mul] at h1x
    have hN3 := preNodeOk_comp_max hD hB hK h3x hNrt (hN1.subst_zero h1x)
      (by simp only [zero_mul, max_eq_left (Nat.zero_le 1)]; omega)
      |>.mono (os₂ := 37 * d * d + 78 * d + 30) (B₂ := 1) (ps₂ := (103 * d * d + 225 * d) / 2 + 33)
        (by omega) (by simp) (by rw [Nat.max_eq_right (Nat.zero_le 1), one_mul]; omega)
    have hN5 := preNodeOk_comp_allGates hD hB hK h5x ((hD.allGates_eq h4x).trans
      (by simp only [DagNode.allGatesStep, ht, zero_mul, beq_self_eq_true])) hN4 hN3.outS
    exact ⟨((hA2.push_self hN3 (by omega) (by omega)).push_self hN4 (by omega) (by omega)).push_self
      hN5 (by omega) (by omega), hN5.mono (by omega) le_rfl (by omega)⟩
  · have hN3 := preNodeOk_comp_allGates hD hB hK h3x
      (Dag.buildRouteValues_predSearchComplete hD hB hK hd hIn).1 hNrt hN1.outS
    have hN5 := preNodeOk_comp_one hD hB hK h5x hN4 hN3 (by omega)
    exact ⟨((hA2.push_self hN3 (by omega) (by omega)).push_self hN4 (by omega) (by omega)).push_self
      hN5 (by omega) (by omega), hN5.mono (by omega) le_rfl (by omega)⟩

/-! ### The memory checkers -/

private theorem buildTraceCheck_preNodeOk {d a w : ℕ} {st : DagState WireExpr SubstExpr AugFamily}
    (hcap : 4 * ((a + d) + ((a + (w + w)) + 1)) ≤ cap)
    (hOS : 25 * d * d + 54 * d + 19 ≤ outSteps) (hPS : 35 * d * d + 70 * d + 9 ≤ preSteps)
    (hIn : (st.buildTraceCheck d a w).1.InDag D)
    (hAll : AllPreNodesOk members D K st.nodes.length outSteps cap preSteps) :
    AllPreNodesOk members D K (st.buildTraceCheck d a w).1.nodes.length outSteps cap preSteps ∧
      D.allGates.getD (st.buildTraceCheck d a w).2 false = true ∧
      PreNodeOk members D K outSteps cap (st.buildTraceCheck d a w).2
        (25 * d * d + 54 * d + 19) 1 2 := by
  dsimp only [DagState.buildTraceCheck] at hIn ⊢
  peel_pushes hIn => [h2x, h3x, h4x, h5x, h6x, h7x]
  obtain ⟨hA1, hNsrt⟩ := buildBitonicSort_preNodeOk hD hB hK (d := d) (by omega) (by omega)
    (by omega) hIn hAll
  have hN2 := preNodeOk_wire_inj hD hB hK members outSteps cap h2x
    (DagBroadcast.nondeg_answerWiringExpr (a + d) ((a + (w + w)) + 1))
    ((DagBroadcast.fanout_answerWiringExpr (a + d) ((a + (w + w)) + 1)).trans (by omega))
    fun _ _ _ _ heq =>
      (DagBroadcast.strictMono_answerWiringExpr (a + d) ((a + (w + w)) + 1)).injective heq
  have hN3 := preNodeOk_comp_one hD hB hK h3x hN2 hNsrt (by omega)
  have hN4 := preNodeOk_leaf hD hB hK members outSteps cap h4x (by simp [Circuit.code]; omega)
  have hN5 := preNodeOk_leaf hD hB hK members outSteps cap h5x (by simp [Circuit.code]; omega)
  have hOpOut := ((hK _).2.1.trans (congrArg (List.length ∘ Prod.snd) (hD.code_eq h4x))).trans
    (show _ = 1 by simp [DagNode.eval, Circuit.code_oneGate])
  have hAdjOut := Dag.outputCount_adjacentRow hD hK h6x hOpOut
  have hOSadj : dagOutSteps D _ ≤ 4 * d + 10 := (dagOutSteps_of_getElem? hD h6x).trans_le (by
    simp only [dagOutStepsStep, (Nat.two_pow_pos d).ne', ↓reduceIte, dagBalFuel,
      Nat.log_pow Nat.one_lt_two, dagOutSteps_of_getElem? hD h4x]
    split_ifs <;> omega)
  have hN6 := (preNodeOk_balanced hD hB hK members outSteps cap h6x (Nat.two_pow_pos d)
    (by omega) (by omega)).mono hOSadj hAdjOut.le le_rfl
  have hAGadj := Dag.allGates_balanced hD h6x (fun h0 => absurd h0 (Nat.two_pow_pos d).ne')
    (fun _ w0 hw0 => by
      simp only [DagCodeFamily.member, AugFamily.memberCode, List.mem_singleton] at hw0
      rw [hw0, AugFamily.output_row]
      omega)
    fun _ => Dag.allGates_leaf hD h4x fun w0 hw0 => by
      simp [Circuit.code_oneGate] at hw0
      omega
  have hN7 := preNodeOk_comp_allGates hD hB hK h7x hAGadj hN6 hN3.outS
  refine ⟨?_, Dag.allGates_comp_left hD h7x hAGadj, hN7.mono (by omega) le_rfl le_rfl⟩
  refine (((((hA1.push_self hN2 ?_ ?_).push_self hN3 ?_ ?_).push_self hN4 ?_ ?_).push_self
    hN5 ?_ ?_).push_self hN6 ?_ ?_).push_self hN7 ?_ ?_ <;> omega

private theorem buildAdviceTraceCheckSlice_preNodeOk {a w n adviceLen base : ℕ}
    {addrs vals : List ℕ} {st : DagState WireExpr SubstExpr AugFamily}
    (hcap : 20 * ((a + Nat.clog 2 (adviceLen + n)) + ((a + (w + w)) + 1)) + 10 ≤ cap)
    (hOS : let d := Nat.clog 2 (adviceLen + n)
      25 * d * d + 54 * d + 22 ≤ outSteps)
    (hPS : let d := Nat.clog 2 (adviceLen + n)
      35 * d * d + 70 * d + 9 ≤ preSteps)
    (hIn : (st.buildAdviceTraceCheckSlice a w n adviceLen base addrs vals).1.1.InDag D)
    (hAll : AllPreNodesOk members D K st.nodes.length outSteps cap preSteps) :
    let d := Nat.clog 2 (adviceLen + n)
    let res := (st.buildAdviceTraceCheckSlice a w n adviceLen base addrs vals).1
    AllPreNodesOk members D K res.1.nodes.length outSteps cap preSteps ∧
      D.allGates.getD res.2 false = true ∧
      PreNodeOk members D K outSteps cap res.2 (25 * d * d + 54 * d + 22) 1 3 := by
  dsimp only [DagState.buildAdviceTraceCheckSlice] at hIn hOS hPS ⊢
  peel_pushes hIn => [h3x]
  have hIn1 := ((PureBuilder.buildTraceCheck ..).extends _).inDag hIn
  peel_pushes hIn1 => [h1x]
  have hN1 := preNodeOk_subst hD hB hK members outSteps cap h1x
    (DagWires.nondeg_adviceSubstSliceExpr a w adviceLen n base addrs vals)
    ((candFanout_adviceSubstSliceExpr a w adviceLen n base addrs vals).trans hcap)
  obtain ⟨hA2, hAG, hNtc⟩ := buildTraceCheck_preNodeOk hD hB hK (by omega) (by omega) (by omega)
    hIn (hAll.push_self hN1 (by omega) (by omega))
  have hN3 := preNodeOk_comp_allGates hD hB hK h3x hAG hNtc hN1.outS
  exact ⟨hA2.push_self hN3 (by omega) (by omega), Dag.allGates_comp_left hD h3x hAG,
    hN3.mono (by omega) le_rfl le_rfl⟩

private theorem buildAugmentedReadCheck_preNodeOk {a w u n base : ℕ}
    {advice : List (Fin (2 ^ a) × Fin (2 ^ (w + 1)))}
    {st : DagState WireExpr SubstExpr AugFamily}
    (hcap : let k := Nat.clog 2 (advice.length + (u + n))
      20 * ((a + k) + ((a + ((w + 1) + (w + 1))) + 1)) + 10 ≤ cap)
    (hOS : let k := Nat.clog 2 (advice.length + (u + n))
      25 * k * k + 54 * k + 25 ≤ outSteps)
    (hPS : let k := Nat.clog 2 (advice.length + (u + n))
      35 * k * k + 70 * k + 9 ≤ preSteps)
    (hIn : (st.buildAugmentedReadCheck u n advice base).1.InDag D)
    (hAll : AllPreNodesOk members D K st.nodes.length outSteps cap preSteps) :
    let k := Nat.clog 2 (advice.length + (u + n))
    let res := st.buildAugmentedReadCheck u n advice base
    AllPreNodesOk members D K res.1.nodes.length outSteps cap preSteps ∧
      D.allGates.getD res.2 false = true ∧
      PreNodeOk members D K outSteps cap res.2 (25 * k * k + 54 * k + 25) 1 4 := by
  dsimp only [DagState.buildAugmentedReadCheck] at hIn hcap hOS hPS ⊢
  peel_pushes hIn => [h3x]
  have hIn1 := ((PureBuilder.buildAdviceTraceCheck ..).extends _).inDag hIn
  peel_pushes hIn1 => [h1x]
  have hN1 := preNodeOk_subst hD hB hK members outSteps cap h1x
    (DagWires.nondeg_readTraceExpr a w u base)
    ((candFanout_readTraceExpr a w u base).trans (by omega))
  obtain ⟨hA2, hAG, hNatc⟩ := buildAdviceTraceCheckSlice_preNodeOk hD hB hK hcap (by omega)
    hPS hIn (hAll.push_self hN1 (by omega) (by omega))
  have hN3 := preNodeOk_comp_allGates hD hB hK h3x hAG hNatc hN1.outS
  exact ⟨hA2.push_self hN3 (by omega) (by omega), Dag.allGates_comp_left hD h3x hAG,
    hN3.mono (by omega) le_rfl le_rfl⟩

/-- **The augmented writer's checker.** Let `D` have its children before their parents and bounded
wires, let `K` be a valid cache for it, and let every node of the state `st` meet the global
budgets `outSteps` and `preSteps`. Take `DagState.buildAugmentedWriterCheck` with `d` commands,
`u` other records, `n` final reads and the advice `advice`, at sorting depth
`k = Nat.clog 2 (advice.length + ((d + u) + n))`, and let `RW` be its record width. If the state
after the builder sits in `D`, `20 * RW + 10 ≤ cap`, and the global budgets are at least
`25 * k * k + 54 * k + 28` and `35 * k * k + 70 * k + 9`, every appended node meets them, and the
checker is marked in `Dag.allGates`, has budgets `25 * k * k + 54 * k + 28`, `1` and `5`, and
answers with at most one output. -/
theorem buildAugmentedWriterCheck_preNodeOk {a w d u n base : ℕ}
    {advice : List (Fin (2 ^ a) × Fin (2 ^ (w + 1)))} {srcE : WireExpr}
    {st : DagState WireExpr SubstExpr AugFamily}
    (hcap : let k := Nat.clog 2 (advice.length + ((d + u) + n))
      20 * ((a + k) + ((a + ((w + 1) + (w + 1))) + 1)) + 10 ≤ cap)
    (hOS : let k := Nat.clog 2 (advice.length + ((d + u) + n))
      25 * k * k + 54 * k + 28 ≤ outSteps)
    (hPS : let k := Nat.clog 2 (advice.length + ((d + u) + n))
      35 * k * k + 70 * k + 9 ≤ preSteps)
    (hIn : (st.buildAugmentedWriterCheck d u n advice srcE base).1.InDag D)
    (hAll : AllPreNodesOk members D K st.nodes.length outSteps cap preSteps) :
    let k := Nat.clog 2 (advice.length + ((d + u) + n))
    let res := st.buildAugmentedWriterCheck d u n advice srcE base
    AllPreNodesOk members D K res.1.nodes.length outSteps cap preSteps ∧
      D.allGates.getD res.2 false = true ∧
      PreNodeOk members D K outSteps cap res.2 (25 * k * k + 54 * k + 28) 1 5 := by
  dsimp only [DagState.buildAugmentedWriterCheck] at hIn hcap hOS hPS ⊢
  peel_pushes hIn => [h3x]
  have hInR := hIn
  dsimp only [DagState.buildAugmentedReadCheck] at hInR
  peel_pushes hInR => [_h3x']
  have h1x := DagState.inDag_push_getElem? ((DagState.push_extends ..).inDag
    (((PureBuilder.buildAdviceTraceCheck ..).extends _).inDag hInR))
  have hN1 := preNodeOk_subst hD hB hK members outSteps cap h1x
    (DagWires.nondeg_commandExpr a w d u srcE)
    ((candFanout_commandExpr a w d u srcE).trans (by omega))
  obtain ⟨hA2, hAG, hNrc⟩ := buildAugmentedReadCheck_preNodeOk hD hB hK hcap (by omega) hPS hIn
    (hAll.push_self hN1 (by omega) (by omega))
  have hN3 := preNodeOk_comp_allGates hD hB hK h3x hAG hNrc hN1.outS
  exact ⟨hA2.push_self hN3 (by omega) (by omega), Dag.allGates_comp_left hD h3x hAG,
    hN3.mono (by omega) le_rfl le_rfl⟩

/-- **The memory check on a slice of the advice.** Let `D` have its children before their parents
and bounded wires, let `K` be a valid cache for it, and let every node of the state `st` meet the
global budgets `outSteps` and `preSteps`. Let the clock outputs `out` have budgets `osOut`, an
output bound `Bout ≥ 1` and `psOut`, let `d = Nat.clog 2 (adviceLen + t)`, and let `RW` be the
record width of the checker. If the state after `DagState.buildCheckMemorySlice` sits in `D`,
`max (20 * RW + 10) (Bout * 2) ≤ cap`, and the global budgets are at least
`osOut + 25 * d * d + 54 * d + 29` and `max (35 * d * d + 70 * d + 9) (psOut + Bout * 9 + 2)`, every
appended node meets them, and the memory check has budgets `osOut + 25 * d * d + 54 * d + 29`,
`Bout * 2` and `psOut + Bout * 9 + 2`. -/
theorem buildCheckMemorySlice_preNodeOk {n checks t w adviceLen base out osOut Bout psOut : ℕ}
    {addrs vals : List ℕ} {st : DagState WireExpr SubstExpr AugFamily} (hBout : 1 ≤ Bout)
    (hOut : PreNodeOk members D K outSteps cap out osOut Bout psOut)
    (hcap : let d := Nat.clog 2 (adviceLen + t)
      max (20 * (((w + 1) + d) + (((w + 1) + (w + w)) + 1)) + 10) (Bout * 2) ≤ cap)
    (hOS : let d := Nat.clog 2 (adviceLen + t)
      osOut + 25 * d * d + 54 * d + 29 ≤ outSteps)
    (hPS : let d := Nat.clog 2 (adviceLen + t)
      max (35 * d * d + 70 * d + 9) (psOut + Bout * 9 + 2) ≤ preSteps)
    (hAll : AllPreNodesOk members D K st.nodes.length outSteps cap preSteps) :
    let d := Nat.clog 2 (adviceLen + t)
    let ((next, i), _) := st.buildCheckMemorySlice n checks t w adviceLen base addrs vals out
    next.InDag D → AllPreNodesOk members D K next.nodes.length outSteps cap preSteps ∧
      PreNodeOk members D K outSteps cap i (osOut + 25 * d * d + 54 * d + 29) (Bout * 2)
        (psOut + Bout * 9 + 2) := by
  dsimp only [DagState.buildCheckMemorySlice] at hcap hOS hPS ⊢
  intro hIn
  peel_pushes hIn => [h4x, h5x, h6x]
  have hIn2 := ((PureBuilder.buildAdviceTraceCheckSlice ..).extends _).inDag hIn
  peel_pushes hIn2 => [h1x, h2x]
  have hN1 := preNodeOk_idE hD hB hK members outSteps cap h1x (by omega)
  have hN2 := preNodeOk_wire hD hB hK members outSteps cap h2x
    (DagWires.nondeg_probePinsExpr checks w)
    (by rw [DagWires.fanout_probePinsExpr]; simp only [EventOutput.probeWidth]; omega)
  obtain ⟨hA3, hAG, hNatc⟩ := buildAdviceTraceCheckSlice_preNodeOk hD hB hK (by omega)
    (by omega) (by omega) hIn
    ((hAll.push_self hN1 (by omega) (by omega)).push_self hN2 (by omega) (by omega))
  have hN4 := preNodeOk_comp_allGates hD hB hK h4x hAG hNatc hN2.outS
  have hN5 := preNodeOk_append hD hB hK h5x hN1 hN4 (by omega)
  have hN6 := preNodeOk_comp hD hB hK h6x hN5 hOut hBout (by omega)
  exact ⟨((hA3.push_self hN4 (by omega) (by omega)).push_self hN5 (by omega) (by omega)).push_self
    hN6 (by omega) (by omega), hN6.mono (by omega) le_rfl (by omega)⟩

end Builders

end Cslib.Circuits.Boolean
