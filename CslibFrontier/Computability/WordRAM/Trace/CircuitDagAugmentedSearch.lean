/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagAugmentedGraph
import CslibFrontier.Computability.Circuit.Boolean.CircuitDagOutPreBound
import CslibFrontier.Computability.WordRAM.Trace.CircuitDagSubstSearch
import CslibFrontier.Tactic.Fits

/-!
# Search budgets at the root of the augmented public circuit

`DagState.buildAugmentedGraphRaw` assembles the augmented public circuit from the event circuitry
of the public clock and of the writer's clock, the memory check of the public clock on a slice of
its advice, and the writer's memory check. This file bounds, at its root, the number of outputs
that `Dag.outPreimagesDesc` lists for a wire (`Dag.OutPreBound`) and the cost of the previous
argument slot search `Dag.argPrevDesc` (`Dag.ArgPrevOk`). The bounds are explicit, the same for
every slice of the advice, and polynomial in the code lengths of the leaf circuits, the widths and
the logarithms of the lengths.

The bounds compose node by node with the constructors of `CircuitDagOutPreBound` and
`CircuitDagSearchBudget`: at a composition the earlier code's bound multiplies the later code's
search cost. The substitution nodes of the instruction lookup and of the two memory checks are
covered by `CircuitDagSubstSearch`, the writer's check with a budget of at least three.

## Main definitions

* `actionClockOutPreBound`, `actionClockArgPrevBound`: the bounds at the root of
  `DagState.buildActionClockRaw`.
* `eventCircuitryOutPreBound`, `eventCircuitryArgPrevBound`: the bounds at the root of
  `DagState.buildEventCircuitryRaw`.
* `augOutPreBound`, `augRemBound`: the bounds at the root of `DagState.buildAugmentedGraphRaw`.

## Main results

* `Dag.buildActionClockRaw_outPreBound_argPrevOk`: the root of the action computation of a clock
  meets `actionClockOutPreBound` and `actionClockArgPrevBound` with any positive budget.
* `Dag.buildEventCircuitryRaw_outPreBound_argPrevOk`: the root of the event circuitry of a clock
  meets `eventCircuitryOutPreBound` and `eventCircuitryArgPrevBound` with any positive budget.
* `Dag.buildAugmentedGraphRaw_outPreBound_argPrevOk`: when the writer fits the word, the root of
  the augmented public circuit meets `augOutPreBound` and `augRemBound` with any budget of at least
  three, for every slice of the advice.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler

open Circuits.Boolean Jobs PublicCount

/-- The bound on the outputs listed for a wire at the root of `DagState.buildActionClockRaw`. -/
@[expose] def actionClockOutPreBound (L : ClockLeaves) (r w : ℕ) : ℕ :=
  let Bpr := 1 + (w + 2) * (2 * (r * w + (w + 1)) + 2)
  let Bfr := max 1 L.addrCode.2.length * 33
  let Bjt := max 1 L.familyCode.2.length + max 1 L.aluCode.2.length
  let q := aluWidth w
  let n := r * w + (w + 1)
  let Bfa := ((Bfr + 1) * (2 * (q + n) + 2)) * Bjt
  2 * (Bpr * Bfa)

/-- The search cost at the root of `DagState.buildActionClockRaw` with `t` ticks. -/
@[expose] def actionClockArgPrevBound (L : ClockLeaves) (r w t : ℕ) : ℕ :=
  let Bpr := 1 + (w + 2) * (2 * (r * w + (w + 1)) + 2)
  let Bad := max 1 L.addrCode.2.length
  let Bfr := Bad * 33
  let kp := pcBits L.progLen
  let v := 5 + (w + (w + w))
  let d := batchLookupCircuit.depth t kp
  let Cfr := Bad * ((kp + 1 + v) * (9 * d * d + 47 * d + 4 * v + 19) + 11) + 3
  let q := aluWidth w
  let n := r * w + (w + 1)
  let Bmid := (Bfr + 1) * (2 * (q + n) + 2)
  let Cfa := 1 + Bmid * 6 + (Bfr + Cfr + 6)
  let CfromR := 1 + Bpr * Cfa + (w + 14)
  1 + 2 * CfromR + 5

/-- The output bound of the action computation is positive. -/
theorem actionClockOutPreBound_pos (L : ClockLeaves) (r w : ℕ) :
    1 ≤ actionClockOutPreBound L r w := by
  simp [actionClockOutPreBound, Nat.one_le_iff_ne_zero]

/-- The bound on the outputs listed for a wire at the root of `DagState.buildEventCircuitryRaw`. -/
@[expose] def eventCircuitryOutPreBound (L : ClockLeaves) (r w k : ℕ) : ℕ :=
  let Dw := OutputBuses.rowWidth r k
  let S := w + 1
  let Bns := 2 * (2 * (Dw + S) + 2)
  let Baux := (2 + Bns) * (2 * (Dw + (Dw + S)) + 2)
  let Bjoin := (actionClockOutPreBound L r w + Baux) *
    (2 * (OutputBuses.actionWidth r w + (Dw + (Dw + S))) + 2)
  let Bcb := max 1 L.allInputsCode.2.length * (max 1 L.selCode.2.length *
    max 1 L.cmpCode.2.length)
  Bjoin * (Bcb + 2 * max 1 L.emitCode.2.length)

/-- The search cost at the root of `DagState.buildEventCircuitryRaw` with `t` ticks. -/
@[expose] def eventCircuitryArgPrevBound (L : ClockLeaves) (r w k t : ℕ) : ℕ :=
  let Dw := OutputBuses.rowWidth r k
  let S := w + 1
  let Bact := actionClockOutPreBound L r w
  let Bns := 2 * (2 * (Dw + S) + 2)
  let Baux := (2 + Bns) * (2 * (Dw + (Dw + S)) + 2)
  let Bjoin := (Bact + Baux) * (2 * (OutputBuses.actionWidth r w + (Dw + (Dw + S))) + 2)
  let Cjoin := Bact + Baux + actionClockArgPrevBound L r w t + (Bns + 20) + 2
  let Ccb := max 1 L.allInputsCode.2.length * (max 1 L.selCode.2.length + 3) + 2
  1 + Bjoin * (Ccb + 7) + Cjoin

/-- The output bound of the event circuitry is positive. -/
theorem eventCircuitryOutPreBound_pos (L : ClockLeaves) (r w k : ℕ) :
    1 ≤ eventCircuitryOutPreBound L r w k := by
  simp [eventCircuitryOutPreBound, Nat.one_le_iff_ne_zero]

/-- The bound on the outputs listed for a wire at the root of `DagState.buildAugmentedGraphRaw`. -/
@[expose] def augOutPreBound (origL writL : ClockLeaves) (r w n t pc : ℕ) : ℕ :=
  let W := w + 1
  (eventCircuitryOutPreBound origL r W (RowAdjacency.busWidth r W pc t) * 2 +
    eventCircuitryOutPreBound writL 40 W (RowAdjacency.busWidth 40 W 0 (writerTicks W n t))) * 2

/-- The search cost at the root of `DagState.buildAugmentedGraphRaw` on an advice slice of
length `adviceLen`. -/
@[expose] def augRemBound (origL writL : ClockLeaves) (r w n t pc adviceLen : ℕ) : ℕ :=
  let W := w + 1
  let kOrig := RowAdjacency.busWidth r W pc t
  let u := writerTicks W n t
  let kWriter := RowAdjacency.busWidth 40 W 0 u
  let BorigClk := eventCircuitryOutPreBound origL r W kOrig
  let dAdv := Nat.clog 2 (adviceLen + t)
  let RWadv := ((W + 1) + dAdv) + (((W + 1) + (W + W)) + 1)
  let Catc := 4 * RWadv * (49 * dAdv + 79) + 2
  let Co := 1 + BorigClk * (EventOutput.probeWidth W * Catc + 4) +
    eventCircuitryArgPrevBound origL r W kOrig t
  let Bclk := BorigClk * 2 + eventCircuitryOutPreBound writL 40 W kWriter
  let Cclk := Co + eventCircuitryArgPrevBound writL 40 W kWriter u + 2
  -- the raw row width `(a + (w + 1)) + 1` of the writer's checker at `a = W + 1`
  let rawW := (W + 1) + W + 1
  let dW := Nat.clog 2 ((t * 3 + u) + Jobs.Writer.StreamPipeline.bitCount W n t)
  let RWw := ((W + 1) + dW) + (((W + 1) + (W + W)) + 1)
  let CwChk := (2 + rawW) * ((1 + rawW) * (4 * RWw * (49 * dW + 79) + 2) + 2) + 2
  1 + Bclk * ((4 + EventOutput.probeWidth W) * CwChk + 4) + Cclk

end Cslib.WordRAM.RegisterTrace.Compiler

namespace Cslib.Circuits.Boolean.Dag

open WireExpr (idE shiftE)
open WordRAM.RegisterTrace WordRAM.RegisterTrace.Compiler PublicCount
open scoped DagState

variable {D : Dag WireExpr SubstExpr AugFamily} {K : DagCache}

/-! ### Composition steps -/

-- The node `wL` on the first wires of the input, appended with the remaining input wires: the
-- block of `DagState.buildShiftRows`, `DagState.buildInstructionDecoder` and
-- `DagState.buildAfterFetch`.
private theorem splitLeft_outPreBound_argPrevOk (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) {budget i n l ca r wL mL mR s B C : ℕ}
    (hca : D.nodes[ca]? = some (.wire n mL idE)) (hl : D.nodes[l]? = some (.comp n wL ca))
    (hr : D.nodes[r]? = some (.wire n mR (shiftE s))) (hx : D.nodes[i]? = some (.append n l r))
    (hPre : D.OutPreBound K wL B) (hArg : D.ArgPrevOk K budget wL C) :
    D.OutPreBound K i (B + 1) ∧ D.ArgPrevOk K budget i (C + 4) := by
  have hPca := outPreBound_shiftE (K := K) hca
  refine ⟨outPreBound_append hD hx ((outPreBound_comp hD hl hPca hPre).mono (by omega))
    (outPreBound_shiftE hr), ?_⟩
  exact (argPrevOk_append hD hx (argPrevOk_comp_mul hD hB hK hl le_rfl hPca (argPrevOk_wire hca)
    hArg) (argPrevOk_wire hr)).mono (by omega)

-- The checker `atc` on the pins `eP` of the outputs of `out`, appended to these outputs: the block
-- of `DagState.buildCheckMemorySlice` and of the root of `DagState.buildAugmentedGraphRaw`.
private theorem attachCheck_outPreBound_argPrevOk (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) {budget idOut pins chk app i outW n mP atc out Bp Catc Bout Cout : ℕ}
    {eP : WireExpr} (hid : D.nodes[idOut]? = some (.wire outW outW idE))
    (hpins : D.nodes[pins]? = some (.wire outW mP eP))
    (hchk : D.nodes[chk]? = some (.comp outW atc pins))
    (happ : D.nodes[app]? = some (.append outW idOut chk))
    (hx : D.nodes[i]? = some (.comp n app out)) (hnd : eP.Nondeg) (hfan : eP.fanout ≤ Bp)
    (hBp : 1 ≤ Bp) (hBout : 1 ≤ Bout) (hAG : D.allGates.getD atc false = true)
    (hPatc : D.OutPreBound K atc 1) (hAatc : D.ArgPrevOk K budget atc Catc)
    (hPout : D.OutPreBound K out Bout) (hAout : D.ArgPrevOk K budget out Cout) :
    D.OutPreBound K i (Bout * 2) ∧ D.ArgPrevOk K budget i (1 + Bout * (Bp * Catc + 4) + Cout) := by
  have hAapp : D.ArgPrevOk K budget app (Bp * Catc + 4) :=
    (argPrevOk_append hD happ (argPrevOk_wire hid) (argPrevOk_comp_mul hD hB hK hchk hBp
      ((outPreBound_wire hpins hnd).mono hfan) (argPrevOk_wire hpins) hAatc)).mono (by omega)
  exact ⟨outPreBound_comp_mul hD hx hBout hPout (outPreBound_append hD happ (outPreBound_shiftE hid)
    (outPreBound_comp_allGates hD hchk hAG hPatc)),
    argPrevOk_comp_mul hD hB hK hx hBout hPout hAout hAapp⟩

/-! ### The clock rows -/

section Clock

variable (hD : D.ChildrenEarlier) (hB : D.WiresBounded) (hK : K.Valid D) {budget : ℕ}
  {st : DagState WireExpr SubstExpr AugFamily}

include hD hB hK

private theorem buildShiftRows_outPreBound_argPrevOk {rowW slotW t : ℕ}
    (hIn : (st.buildShiftRows rowW slotW t).1.InDag D) :
    let i := (st.buildShiftRows rowW slotW t).2
    D.OutPreBound K i 2 ∧ D.ArgPrevOk K budget i 5 := by
  dsimp only [DagState.buildShiftRows] at hIn ⊢
  peel_pushes hIn => [h1x, h2x, h3x, h4x, h5x]
  exact splitLeft_outPreBound_argPrevOk hD hB hK h2x h3x h4x h5x (outPreBound_shiftE h1x)
    (argPrevOk_wire h1x)

private theorem buildJoin_outPreBound_argPrevOk {n t a b l r Bl Cl Br Cr : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hBlr : 1 ≤ Bl + Br)
    (hPl : D.OutPreBound K l Bl) (hAl : D.ArgPrevOk K budget l Cl)
    (hPr : D.OutPreBound K r Br) (hAr : D.ArgPrevOk K budget r Cr)
    (hIn : (st.buildJoin n t a b l r).1.InDag D) :
    let i := (st.buildJoin n t a b l r).2
    D.OutPreBound K i ((Bl + Br) * (2 * (a + b) + 2)) ∧
      D.ArgPrevOk K budget i (Bl + Br + Cl + Cr + 2) := by
  dsimp only [DagState.buildJoin] at hIn ⊢
  peel_pushes hIn => [h1x, h2x, h3x]
  have hPapp := outPreBound_append hD h1x hPl hPr
  exact ⟨outPreBound_comp_mul hD h3x hBlr hPapp ((outPreBound_wire h2x
      (DagWires.nondeg_rowPinsExpr t ha hb)).mono (DagWires.fanout_rowPinsExpr a b t)),
    (argPrevOk_comp_mul hD hB hK h3x hBlr hPapp (argPrevOk_append hD h1x hAl hAr)
      (argPrevOk_wire h2x)).mono (by omega)⟩

private theorem buildPrepare_outPreBound_argPrevOk {r w k t : ℕ}
    (hr : 0 < r) (hw : 0 < w) (hk : 0 < k) (hIn : (st.buildPrepare r w k t).1.InDag D) :
    let i := (st.buildPrepare r w k t).2
    D.OutPreBound K i (1 + (w + 2) * (2 * (r * w + (w + 1)) + 2)) ∧
      D.ArgPrevOk K budget i (w + 14) := by
  dsimp only [DagState.buildPrepare] at hIn ⊢
  peel_pushes hIn => [h1x, h2x, h3x, h4x, h5x, h6x, h7x, h8x, h9x, h10x, h11x, h12x]
  have hP1 := outPreBound_shiftE (K := K) h1x
  have hA1 := argPrevOk_wire (K := K) (budget := budget) h1x
  have hP9 : D.OutPreBound K _ (w + 2) := (outPreBound_append hD h9x (outPreBound_comp hD h8x hP1
    (outPreBound_replicate hD h7x ((outPreBound_wire h6x (DagWires.nondeg_regPinsExpr hk)).mono
      (DagWires.fanout_regPinsExpr w k)))) (outPreBound_shiftE h2x)).mono (by omega)
  have hA9 := argPrevOk_append hD h9x (argPrevOk_comp_mul hD hB hK h8x le_rfl hP1 hA1
    (argPrevOk_replicate hD h7x (argPrevOk_wire h6x))) (argPrevOk_wire h2x)
  have hP10 := (outPreBound_wire (K := K) h10x (DagWires.nondeg_rowPinsExpr t (Nat.mul_pos hr hw)
    (by omega))).mono (DagWires.fanout_rowPinsExpr (r * w) (w + 1) t)
  have hP5 := outPreBound_comp hD h5x hP1 (outPreBound_replicate hD h4x (outPreBound_shiftE h3x))
  have hA5 := argPrevOk_comp_mul hD hB hK h5x le_rfl hP1 hA1
    (argPrevOk_replicate hD h4x (argPrevOk_wire h3x))
  exact ⟨(outPreBound_append hD h12x hP5 (outPreBound_comp_mul hD h11x (by omega) hP9 hP10)).mono
      (by omega),
    (argPrevOk_append hD h12x hA5 (argPrevOk_comp_mul hD hB hK h11x (by omega) hP9 hA9
      (argPrevOk_wire h10x))).mono (by omega)⟩

private theorem buildFetchRowsRaw_outPreBound_argPrevOk {w k ticks : ℕ} {L : ClockLeaves}
    (hbg : 0 < budget) (hticks : 0 < ticks) (hIn : (st.buildFetchRowsRaw w k ticks L).1.InDag D) :
    let i := (st.buildFetchRowsRaw w k ticks L).2
    let Bad := max 1 L.addrCode.2.length
    let kp := pcBits L.progLen
    let v := 5 + (w + (w + w))
    let d := batchLookupCircuit.depth ticks kp
    D.OutPreBound K i (Bad * 33) ∧
      D.ArgPrevOk K budget i
        (Bad * ((kp + 1 + v) * (9 * d * d + 47 * d + 4 * v + 19) + 11) + 3) := by
  dsimp only [DagState.buildFetchRowsRaw] at hIn ⊢
  peel_pushes hIn => [h4x]
  have hInF := ((PureBuilder.buildFetchRaw ..).extends _).inDag hIn
  peel_pushes hInF => [h1x, h2x]
  dsimp only [DagState.buildFetchRaw, DagState.buildInstructionDecoder] at hIn h4x ⊢
  peel_pushes hIn => [h5x, h6x, h7x, h8x, h9x, h10x, h11x]
  obtain ⟨hPcl, hAcl⟩ := buildCompactLookup_outPreBound_argPrevOk hD hB hK hbg hticks hIn
  set kp := pcBits L.progLen
  set v := 5 + (w + (w + w))
  set d := batchLookupCircuit.depth ticks kp
  have hP5 : D.OutPreBound K _ 32 :=
    (outPreBound_leaf h5x).mono (le_of_eq (by simp [Circuit.code]))
  obtain ⟨hP9, hA9⟩ := splitLeft_outPreBound_argPrevOk hD hB hK h6x h7x h8x h9x hP5
    (argPrevOk_leaf (budget := budget) h5x)
  have hP11 : D.OutPreBound K _ 33 :=
    (outPreBound_comp hD h11x hPcl (outPreBound_replicate hD h10x hP9)).mono (by omega)
  have hP2 := outPreBound_replicate hD h2x ((outPreBound_leaf (K := K) h1x).mono (le_max_right 1 _))
  have hA11 : D.ArgPrevOk K budget _ ((kp + 1 + v) * (9 * d * d + 47 * d + 4 * v + 19) + 11) :=
    (argPrevOk_comp_mul hD hB hK h11x le_rfl hPcl hAcl (argPrevOk_replicate hD h10x hA9)).mono
      (by omega)
  exact ⟨outPreBound_comp_mul hD h4x (le_max_left _ _) hP2 hP11,
    (argPrevOk_comp_mul hD hB hK h4x (le_max_left _ _) hP2
      (argPrevOk_replicate hD h2x (argPrevOk_leaf h1x)) hA11).mono (by omega)⟩

private theorem buildJointRaw_outPreBound_argPrevOk {r w : ℕ} {L : ClockLeaves}
    (hIn : (st.buildJointRaw r w L).1.InDag D) :
    let i := (st.buildJointRaw r w L).2
    D.OutPreBound K i (max 1 L.familyCode.2.length + max 1 L.aluCode.2.length) ∧
      D.ArgPrevOk K budget i 5 := by
  dsimp only [DagState.buildJointRaw] at hIn ⊢
  peel_pushes hIn => [h1x, h2x, h3x, h4x, h5x]
  have hP3 := outPreBound_shiftE (K := K) h3x
  exact ⟨outPreBound_append hD h5x ((outPreBound_leaf h1x).mono (le_max_right 1 _))
      ((outPreBound_comp hD h4x hP3 ((outPreBound_leaf h2x).mono (le_max_right 1 _))).mono
        (by omega)),
    (argPrevOk_append hD h5x (argPrevOk_leaf h1x) (argPrevOk_comp_mul hD hB hK h4x le_rfl hP3
      (argPrevOk_wire h3x) (argPrevOk_leaf h2x))).mono (by omega)⟩

private theorem buildAfterFetch_outPreBound_argPrevOk {a q n t rom c Brom Crom Bc Cc : ℕ}
    (hq : 0 < q) (hn : 0 < n) (hProm : D.OutPreBound K rom Brom)
    (hArom : D.ArgPrevOk K budget rom Crom) (hPc : D.OutPreBound K c Bc)
    (hAc : D.ArgPrevOk K budget c Cc) (hIn : (st.buildAfterFetch a q n t rom c).1.InDag D) :
    let i := (st.buildAfterFetch a q n t rom c).2
    let Bmid := (Brom + 1) * (2 * (q + n) + 2)
    D.OutPreBound K i (Bmid * Bc) ∧
      D.ArgPrevOk K budget i (1 + Bmid * (1 + Cc) + (Brom + Crom + 6)) := by
  dsimp only [DagState.buildAfterFetch] at hIn ⊢
  peel_pushes hIn => [h1x, h2x, h3x, h4x, h5x, h6x, h7x, h8x]
  obtain ⟨hP4, hA4⟩ := splitLeft_outPreBound_argPrevOk hD hB hK h1x h2x h3x h4x hProm hArom
  have hP5 := (outPreBound_wire (K := K) h5x (DagWires.nondeg_rowPinsExpr t hq hn)).mono
    (DagWires.fanout_rowPinsExpr q n t)
  have hP6 := outPreBound_comp_mul hD h6x (by omega) hP4 hP5
  exact ⟨outPreBound_comp_mul hD h8x (Nat.mul_pos (by omega) (by omega)) hP6
      (outPreBound_replicate hD h7x hPc),
    argPrevOk_comp_mul hD hB hK h8x (Nat.mul_pos (by omega) (by omega)) hP6
      ((argPrevOk_comp_mul hD hB hK h6x (by omega) hP4 hA4 (argPrevOk_wire h5x)).mono
        (by omega)) (argPrevOk_replicate hD h7x hAc)⟩

/-- **The action computation of a clock.** Let `D` have its children before their parents and
bounded wires, and let the cache `K` be valid for `D`. For `r`, `w` and `k` positive and at least
one tick, if the state after `DagState.buildActionClockRaw` sits in `D`, then its root lists at
most `actionClockOutPreBound L r w` outputs for every wire, and with any positive budget its
search costs `actionClockArgPrevBound L r w t` steps. -/
theorem buildActionClockRaw_outPreBound_argPrevOk {r w k t : ℕ} {L : ClockLeaves}
    (hbg : 0 < budget) (hr : 0 < r) (hw : 0 < w) (hk : 0 < k) (ht : 0 < t)
    (hIn : (st.buildActionClockRaw r w k t L).1.InDag D) :
    let i := (st.buildActionClockRaw r w k t L).2
    D.OutPreBound K i (actionClockOutPreBound L r w) ∧
      D.ArgPrevOk K budget i (actionClockArgPrevBound L r w t) := by
  dsimp only [DagState.buildActionClockRaw] at hIn ⊢
  peel_pushes hIn => [h6x, h7x]
  have hIn4 := ((PureBuilder.buildAfterFetch ..).extends _).inDag hIn
  have hIn3 := ((PureBuilder.buildJointRaw ..).extends _).inDag hIn4
  have hIn2 := ((PureBuilder.buildFetchRowsRaw ..).extends _).inDag hIn3
  have hIn1 := ((PureBuilder.buildPrepare ..).extends _).inDag hIn2
  obtain ⟨hPsh, hAsh⟩ := buildShiftRows_outPreBound_argPrevOk hD hB hK (budget := budget) hIn1
  obtain ⟨hPpr, hApr⟩ := buildPrepare_outPreBound_argPrevOk hD hB hK (budget := budget) hr hw hk
    hIn2
  obtain ⟨hPfr, hAfr⟩ := buildFetchRowsRaw_outPreBound_argPrevOk hD hB hK hbg ht hIn3
  obtain ⟨hPjt, hAjt⟩ := buildJointRaw_outPreBound_argPrevOk hD hB hK (budget := budget) hIn4
  obtain ⟨hPfa, hAfa⟩ := buildAfterFetch_outPreBound_argPrevOk hD hB hK (a := 2 * k)
    (q := aluWidth w) (n := r * w + (w + 1)) (t := t) (Nat.add_pos_left (by decide) _) (by omega)
    hPfr hAfr hPjt hAjt hIn
  have hP6 := outPreBound_comp_mul hD h6x (by omega) hPpr hPfa
  exact ⟨outPreBound_comp_mul hD h7x (by omega) hPsh hP6,
    argPrevOk_comp_mul hD hB hK h7x (by omega) hPsh hAsh
      (argPrevOk_comp_mul hD hB hK h6x (by omega) hPpr hApr hAfa)⟩

private theorem buildRowAux_outPreBound_argPrevOk {Dw S t : ℕ} (hDw : 0 < Dw) (hS : 0 < S)
    (hIn : (st.buildRowAux Dw S t).1.InDag D) :
    let i := (st.buildRowAux Dw S t).2
    let Bns := 2 * (2 * (Dw + S) + 2)
    D.OutPreBound K i ((2 + Bns) * (2 * (Dw + (Dw + S)) + 2)) ∧
      D.ArgPrevOk K budget i (Bns + 20) := by
  dsimp only [DagState.buildRowAux] at hIn ⊢
  have hIn8 := ((PureBuilder.buildJoin ..).extends _).inDag hIn
  have hIn7 := ((PureBuilder.buildJoin ..).extends _).inDag hIn8
  peel_pushes hIn7 => [h2x, h3x, h4x, h5x, h6x, h7x]
  obtain ⟨hPsh, hAsh⟩ := buildShiftRows_outPreBound_argPrevOk hD hB hK (budget := budget) hIn7
  have hP5 := outPreBound_shiftE (K := K) h5x
  have hP6 : D.OutPreBound K _ 1 :=
    (outPreBound_comp hD h6x hP5 (outPreBound_shiftE h4x)).mono (by omega)
  have hP3 : D.OutPreBound K _ 2 :=
    (outPreBound_comp_mul hD h3x (by omega) hPsh (outPreBound_shiftE h2x)).mono (by omega)
  obtain ⟨hPns, hAns⟩ := buildJoin_outPreBound_argPrevOk hD hB hK hDw hS (by omega) hP6
    (argPrevOk_comp_mul hD hB hK h6x le_rfl hP5 (argPrevOk_wire h5x) (argPrevOk_wire h4x))
    (outPreBound_shiftE h7x) (argPrevOk_wire h7x) hIn8
  obtain ⟨hP, hA⟩ := buildJoin_outPreBound_argPrevOk hD hB hK (a := Dw) (b := Dw + S) hDw
    (by omega) (by omega) hP3
    (argPrevOk_comp_mul hD hB hK h3x (by omega) hPsh hAsh (argPrevOk_wire h2x)) hPns hAns hIn
  exact ⟨hP.mono (Nat.mul_le_mul_right _ (by omega)), hA.mono (by omega)⟩

/-- **The event circuitry of a clock.** Let `D` have its children before their parents and
bounded wires, and let the cache `K` be valid for `D`. For `r`, `w` and `k` positive and at least
one tick, if the state after `DagState.buildEventCircuitryRaw` sits in `D`, then its root lists at
most `eventCircuitryOutPreBound L r w k` outputs for every wire, and with any positive budget its
search costs `eventCircuitryArgPrevBound L r w k t` steps. -/
theorem buildEventCircuitryRaw_outPreBound_argPrevOk {r w k t : ℕ} {L : ClockLeaves}
    (hbg : 0 < budget) (hr : 0 < r) (hw : 0 < w) (hk : 0 < k) (ht : 0 < t)
    (hIn : (st.buildEventCircuitryRaw r w k t L).1.InDag D) :
    let i := (st.buildEventCircuitryRaw r w k t L).2
    D.OutPreBound K i (eventCircuitryOutPreBound L r w k) ∧
      D.ArgPrevOk K budget i (eventCircuitryArgPrevBound L r w k t) := by
  dsimp only [DagState.buildEventCircuitryRaw, DagState.buildComparisonBankRaw,
    DagState.buildEmitRowRaw] at hIn ⊢
  peel_pushes hIn => [h1x, h2x, h3x, h4x, h5x, h6x, h7x, h8x, h9x, h10x, h11x, h12x, h13x]
  have hIn1 := ((PureBuilder.buildJoin ..).extends _).inDag hIn
  have hIn0 := ((PureBuilder.buildRowAux ..).extends _).inDag hIn1
  have hBact := actionClockOutPreBound_pos L r w
  obtain ⟨hPact, hAact⟩ := buildActionClockRaw_outPreBound_argPrevOk hD hB hK hbg hr hw hk ht hIn0
  obtain ⟨hPaux, hAaux⟩ := buildRowAux_outPreBound_argPrevOk hD hB hK (budget := budget)
    (Dw := OutputBuses.rowWidth r k) (S := w + 1) (t := t) (Nat.mul_pos (by omega) hk) (by omega)
    hIn1
  obtain ⟨hPj, hAj⟩ := buildJoin_outPreBound_argPrevOk hD hB hK (a := OutputBuses.actionWidth r w)
    (b := OutputBuses.rowWidth r k + (OutputBuses.rowWidth r k + (w + 1)))
    (by simp [OutputBuses.actionWidth]) (by omega) (by omega) hPact hAact hPaux hAaux hIn
  have hP2 := (outPreBound_leaf (K := K) h2x).mono (le_max_right 1 _)
  have hP1 := (outPreBound_leaf (K := K) h1x).mono (le_max_right 1 _)
  have hP4 := outPreBound_comp_mul hD h4x (le_max_left _ _) hP2
    ((outPreBound_leaf (K := K) h3x).mono (le_max_right 1 _))
  have hA5 : D.ArgPrevOk K budget _ (max 1 L.selCode.2.length + 3) :=
    (argPrevOk_replicate hD h5x (argPrevOk_comp_mul hD hB hK h4x (le_max_left _ _) hP2
      (argPrevOk_leaf h2x) (argPrevOk_leaf h3x))).mono (by omega)
  have hP9 := (outPreBound_wire (K := K) h8x (DagWires.nondeg_emitterPinsExpr r w k)).mono
    (DagWires.fanout_emitterPinsExpr r w k).le
  have hA12 : D.ArgPrevOk K budget _ (max 1 L.allInputsCode.2.length *
      (max 1 L.selCode.2.length + 3) + 2 + 7) :=
    (argPrevOk_append hD h12x (argPrevOk_replicate hD h7x (argPrevOk_comp_mul hD hB hK h6x
      (le_max_left _ _) hP1 (argPrevOk_leaf h1x) hA5)) (argPrevOk_replicate hD h11x
        (argPrevOk_comp_mul hD hB hK h10x (by omega) hP9 (argPrevOk_wire h8x)
          (argPrevOk_leaf h9x)))).mono (by omega)
  exact ⟨outPreBound_comp_mul hD h13x (Nat.mul_pos (by omega) (by omega)) hPj
      (outPreBound_append hD h12x (outPreBound_replicate hD h7x (outPreBound_comp_mul hD h6x
        (le_max_left _ _) hP1 (outPreBound_replicate hD h5x hP4))) (outPreBound_replicate hD h11x
          (outPreBound_comp_mul hD h10x (by omega) hP9
            ((outPreBound_leaf h9x).mono (le_max_right 1 _))))),
    argPrevOk_comp_mul hD hB hK h13x (Nat.mul_pos (by omega) (by omega)) hPj hAj hA12⟩

end Clock

/-! ### The augmented public circuit -/

private theorem buildCheckMemorySlice_outPreBound_argPrevOk (hD : D.ChildrenEarlier)
    (hB : D.WiresBounded) (hK : K.Valid D) {budget n checks t w adviceLen base out Bout Cout : ℕ}
    {addrs vals : List ℕ} {st : DagState WireExpr SubstExpr AugFamily}
    (hbg : 0 < budget) (hd : 1 ≤ Nat.clog 2 (adviceLen + t)) (hBout : 1 ≤ Bout)
    (hPout : D.OutPreBound K out Bout) (hAout : D.ArgPrevOk K budget out Cout) :
    let ((next, i), _) := st.buildCheckMemorySlice n checks t w adviceLen base addrs vals out
    let d := Nat.clog 2 (adviceLen + t)
    let RW := ((w + 1) + d) + (((w + 1) + (w + w)) + 1)
    next.InDag D → D.OutPreBound K i (Bout * 2) ∧
      D.ArgPrevOk K budget i
        (1 + Bout * (EventOutput.probeWidth w * (4 * RW * (49 * d + 79) + 2) + 4) + Cout) := by
  dsimp only [DagState.buildCheckMemorySlice]
  intro hIn
  peel_pushes hIn => [h4x, h5x, h6x]
  obtain ⟨hAG, hPatc, hAatc⟩ :=
    buildAdviceTraceCheckSlice_allGates_outPreBound_argPrevOk hD hB hK hbg hd hIn
  replace hIn := ((PureBuilder.buildAdviceTraceCheckSlice ..).extends _).inDag hIn
  peel_pushes hIn => [h1x, h2x]
  exact attachCheck_outPreBound_argPrevOk hD hB hK h1x h2x h4x h5x h6x
    (DagWires.nondeg_probePinsExpr checks w) (DagWires.fanout_probePinsExpr checks w).le
    (by simp [EventOutput.probeWidth]) hBout hAG hPatc hAatc hPout hAout

-- The writer fits the word, so its memory check sorts at most `2 ^ (W + 4)` records.
private theorem clog_writerCheck_le {r W n t : ℕ} (hW : 1 ≤ W) (h : WriterFits r W n t) :
    Nat.clog 2 ((t * 3 + writerTicks W n t) + Jobs.Writer.StreamPipeline.bitCount W n t) ≤
      W + 4 := by
  unfold WriterFits at h
  have hfit1 : writerBase r W t + ((t + 2) * (n / 8) + 1) < 2 ^ W := by fits
  have hfit2 : writerBase r W t + Jobs.Writer.StreamPipeline.bitCount W n t < 2 ^ W := by fits
  have hbase_ge : t * (2 * W + 9) + (2 * W + 2) ≤ writerBase r W t := by
    simp only [writerBase, writerInput, commandSource, EventOutput.outputWidth,
      EventOutput.probeWidth, Nat.zero_add, Nat.mul_one]
    have : t * (2 * W + 9) = t * 2 + t * (W + 1 + W + 1 + 3) + 2 * t := by ring
    have := Nat.mul_le_mul_left t (show 2 ≤ r + 2 by omega)
    omega
  have h8base : (16 * W + 57) * t + 11 ≤ 8 * writerBase r W t := by
    have := Nat.mul_le_mul_left 8 hbase_ge
    have : 8 * (t * (2 * W + 9) + (2 * W + 2)) = (16 * W + 72) * t + (16 * W + 16) := by ring
    have := Nat.mul_le_mul_right t (show 16 * W + 57 ≤ 16 * W + 72 by omega)
    omega
  have hn8 : n / 8 ≤ (t + 2) * (n / 8) := Nat.le_mul_of_pos_left _ (by omega)
  have hpow : 2 ^ (W + 4) = 16 * 2 ^ W := by rw [pow_add]; ring
  have hwt : t * 3 + writerTicks W n t = (16 * W + 57) * t + 5 * (n / 8) + 11 := by
    unfold writerTicks; ring
  exact (Nat.clog_le_iff_le_pow (by decide)).2 (by omega)

/-- **The augmented public circuit.** Let `D` be the `Dag` built by
`DagState.buildAugmentedGraphRaw` on any leaves, any program-counter width `pc` and any slice of
the advice of length `adviceLen`, let its children precede their parents and its wires be bounded,
and let the cache `K` be valid for `D`. If `r` and `t` are positive, `adviceLen + t ≥ 2` and the
writer fits the word (`PublicCount.WriterFits r (w + 1) n t`), then the root of `D` lists at most
`augOutPreBound origL writL r w n t pc` outputs for every wire, and with any budget of at least
three its search costs `augRemBound origL writL r w n t pc adviceLen` steps. -/
theorem buildAugmentedGraphRaw_outPreBound_argPrevOk (hD : D.ChildrenEarlier)
    (hB : D.WiresBounded) (hK : K.Valid D) {origL writL : ClockLeaves}
    {budget r w n t pc adviceLen base : ℕ} {addrs vals : List ℕ}
    (hbg : 3 ≤ budget) (hr : 0 < r) (ht : 0 < t) (hadv : 2 ≤ adviceLen + t)
    (hfit : PublicCount.WriterFits r (w + 1) n t)
    (hEq : D = (DagState.buildAugmentedGraphRaw origL writL r w n t pc adviceLen base
      addrs vals).1) :
    D.OutPreBound K D.root (augOutPreBound origL writL r w n t pc) ∧
      D.ArgPrevOk K budget D.root (augRemBound origL writL r w n t pc adviceLen) := by
  have hroot : D.root = (DagState.buildAugmentedGraphRaw origL writL r w n t pc adviceLen base
      addrs vals).1.root := congrArg Dag.root hEq
  dsimp only [DagState.buildAugmentedGraphRaw, DagState.buildAttachWriterInput, augOutPreBound,
    augRemBound] at hEq hroot ⊢
  have hIn := hEq ▸ DagState.inDag_toDag _ _
  rw [hroot]; dsimp only [DagState.toDag]
  peel_pushes hIn => [h8x, h9x, h10x]
  have hsrcLt : ∀ j < t * 3,
      (DagWires.writerSourceExpr r (w + 1) t).eval j < 2 ^ ((w + 1) + 1) - 1 := fun j hj => by
    have h : (writerSourceIndex r (w + 1) t ⟨j, hj⟩).val < 2 ^ (w + 1) :=
      (writerSourceIndex_lt_input r (w + 1) t ⟨j, hj⟩).trans hfit.writerInput_fits
    rw [DagWires.eval_writerSourceExpr r (w + 1) t ⟨j, hj⟩, pow_succ]
    omega
  obtain ⟨hAGw, hPwc, hAwc⟩ := buildAugmentedWriterCheck_nil_allGates_outPreBound_argPrevOk hD hB
    hK hbg (by omega) (le_trans (by decide : 1 ≤ Nat.clog 2 2) (Nat.clog_mono_right 2 (by omega)))
    hsrcLt (by have := clog_writerCheck_le (by omega) hfit; omega) hIn
  replace hIn := ((PureBuilder.buildAugmentedWriterCheck ..).extends _).inDag hIn
  peel_pushes hIn => [h1x, h2x, h3x, h5x, h6x]
  obtain ⟨hPw, hAw⟩ := buildEventCircuitryRaw_outPreBound_argPrevOk hD hB hK (budget := budget)
    (r := 40) (w := (w + 1)) (L := writL) (by omega) (by omega) (by omega)
    (by simp [RowAdjacency.busWidth]) (by simp [PublicCount.writerTicks]) hIn
  replace hIn := ((PureBuilder.buildEventCircuitryRaw ..).extends _).inDag hIn
  have hIn0 := ((PureBuilder.buildCheckMemorySlice ..).extends _).inDag hIn
  obtain ⟨hPo, hAo⟩ := buildEventCircuitryRaw_outPreBound_argPrevOk hD hB hK (budget := budget)
    (r := r) (w := (w + 1)) (L := origL) (by omega) (by omega) (by omega)
    (by simp [RowAdjacency.busWidth]) ht hIn0
  obtain ⟨hPo', hAo'⟩ := buildCheckMemorySlice_outPreBound_argPrevOk hD hB hK (by omega)
    (le_trans (by decide : 1 ≤ Nat.clog 2 2) (Nat.clog_mono_right 2 hadv))
    (eventCircuitryOutPreBound_pos origL r (w + 1) _) hPo hAo hIn
  have hPos := eventCircuitryOutPreBound_pos origL r (w + 1) (RowAdjacency.busWidth r (w + 1) pc t)
  exact attachCheck_outPreBound_argPrevOk hD hB hK h5x h6x h8x h9x h10x
    (DagWires.nondeg_writerInputsExpr _ _ _ _ _ (DagWires.nondeg_writerSourceExpr _ _ _))
    (by simp [DagWires.fanout_writerInputsExpr]) (by omega) (by omega) hAGw hPwc hAwc
    ((outPreBound_parallel hD h3x (outPreBound_parallel hD h1x hPo' hPw)
      (outPreBound_shiftE h2x)).mono (by omega))
    ((argPrevOk_parallel hD h3x (argPrevOk_parallel hD h1x hAo' hAw) (argPrevOk_wire h2x)).mono
      (by omega))

end Cslib.Circuits.Boolean.Dag
