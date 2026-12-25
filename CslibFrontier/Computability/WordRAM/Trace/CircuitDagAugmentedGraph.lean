/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagChecker
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagEventBuilders

/-!
# The circuit DAG of the augmented public circuit

`PublicCount.augmentedGraphCircuit` runs the public clock with its memory check and the writer's
clock side by side, followed by the writer's memory check, which reads its commands from the public
clock and its probes from the writer's clock (`EventOutput.attachWriter`). This module assembles the
`DagState` builders of these parts into one builder, `DagState.buildAugmentedGraphRaw`. It reads the
leaf circuits and program tables of both clocks from `ClockLeaves`, and the advice of the public
clock's memory check from a slice `(adviceLen, base, addrs, vals)`. The resulting `Dag` has `247`
nodes plus `68` per level of the two batch lookups and `39` per level of the two memory sorters,
whose depths are base-2 logarithms of the numbers of records they sort.

On any slice the DAG is `augmentedDagSlice`, and on the whole advice lists it is `augmentedDag`,
whose root realizes `PublicCount.augmentedGraphCircuit`. Of the slice, `adviceLen` sets the depth of
the advice checker, while `base`, `addrs` and `vals` enter only through its substitution node, at
index `augmentedDagAdviceSubIdx`. The module also shows that the builders of the clock rows and of
the event circuitry are pure in the sense of `PureBuilder`.

## Main definitions

* `DagState.buildAttachWriterInput`: the input stage of `EventOutput.attachWriter`.
* `DagState.buildAugmentedGraphRaw`: the builder of the augmented public circuit.
* `augmentedDagSlice`, `augmentedDag`: its DAG on a slice of the advice and on the whole advice.
* `augmentedDagAdviceSubIdx`: the index of the advice substitution node.

## Main results

* `augmentedDagSlice_spec`: every `augmentedDagSlice` is well formed, has the node count above,
  and realizes `EventOutput.attachWriter` of the public clock checked against the advice slice.
* `augmentedDag_realizes`: `augmentedDag` realizes `PublicCount.augmentedGraphCircuit`.
* `PureBuilder.buildJoin`, `PureBuilder.buildPrepare`, `PureBuilder.buildFetchRaw`,
  `PureBuilder.buildFetchRowsRaw`, `PureBuilder.buildJointRaw`, `PureBuilder.buildAfterFetch`,
  `PureBuilder.buildRowAux`, `PureBuilder.buildEventCircuitryRaw`,
  `PureBuilder.buildAttachWriterInput`: these builders are pure.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.DagState

open WireExpr (idE)
open WordRAM.RegisterTrace WordRAM.RegisterTrace.Compiler
open Jobs Jobs.Writer OutputBuses PublicClock PublicCount RowAdjacency

variable {S F : Type*}

/-- Append `(A.parallel B).parallel (Circuit.id signature n)` in 3 nodes, given a node `orig` for
`A` on `x` inputs and a node `writ` for `B` on `y` inputs. This is the input stage of
`EventOutput.attachWriter`. -/
def buildAttachWriterInput (s : DagState WireExpr S F) (x y n orig writ : ℕ) :
    DagState WireExpr S F × ℕ :=
  let (s, both) := s.push (.parallel x y orig writ)
  let (s, reads) := s.push (.wire n n idE)
  s.push (.parallel (x + y) n both reads)

/-- Append `PublicCount.augmentedGraphCircuit`, reading the leaves and program tables of the public
clock and of the writer's clock from `origLeaves` and `writerLeaves`, and the advice of the public
clock's memory check from the slice `(adviceLen, base, addrs, vals)`. Returns the DAG and the index
of the advice substitution node. -/
def buildAugmentedGraphRaw (origLeaves writerLeaves : ClockLeaves)
    (r w n t pc adviceLen base : ℕ) (addrs vals : List ℕ) :
    Dag WireExpr SubstExpr AugFamily × ℕ :=
  let W := w + 1
  let u := writerTicks W n t
  let x := clockWidth (rowWidth r (busWidth r W pc t)) (W + 1) t
  let y := clockWidth (rowWidth 40 (busWidth 40 W 0 u)) (W + 1) u
  let o := t * ((r + 2) * 1) + t * EventOutput.outputWidth W + 1
  let c := u * ((40 + 2) * 1)
  let nReads := StreamPipeline.bitCount W n t
  let outW := (o + (c + u * EventOutput.outputWidth W)) + nReads
  let s : DagState WireExpr SubstExpr AugFamily := empty
  let (s, origClock) := s.buildEventCircuitryRaw r W (busWidth r W pc t) t origLeaves
  let ((s, orig), subIdx) := s.buildCheckMemorySlice x (t * ((r + 2) * 1)) t W
    adviceLen base addrs vals origClock
  let (s, writ) := s.buildEventCircuitryRaw 40 W (busWidth 40 W 0 u) u writerLeaves
  let (s, clkOut) := s.buildAttachWriterInput x y nReads orig writ
  let (s, idOut) := s.push (.wire outW outW idE)
  let (s, wIn) := s.push (.wire outW (t * 3 + (u * EventOutput.probeWidth W + nReads))
    (DagWires.writerInputsExpr (t * 3) o c u w (DagWires.writerSourceExpr r W t)))
  let (s, wChk) := s.buildAugmentedWriterCheck (a := W + 1) (w := w) (t * 3) u nReads []
    (DagWires.writerSourceExpr r W t) (writerBase r W t)
  let (s, chk) := s.push (.comp outW wChk wIn)
  let (s, app) := s.push (.append outW idOut chk)
  let (s, root) := s.push (.comp ((x + y) + nReads) app clkOut)
  (s.toDag root, subIdx)

end Cslib.Circuits.Boolean.DagState

/-! ### The clock and event-circuitry builders are pure -/

namespace Cslib.Circuits.Boolean.PureBuilder

open WordRAM.RegisterTrace.Compiler

variable {S F : Type*}

section

attribute [local simp] DagState.push

private theorem buildShiftRows (rowW slotW t : ℕ) :
    PureBuilder (fun s : DagState WireExpr S F => s.buildShiftRows rowW slotW t) :=
  of_eq fun _ => by simp [DagState.buildShiftRows]

/-- `DagState.buildJoin` is pure. -/
theorem buildJoin (n t a b l r : ℕ) :
    PureBuilder (fun s : DagState WireExpr S F => s.buildJoin n t a b l r) :=
  of_eq fun _ => by simp [DagState.buildJoin]

/-- `DagState.buildPrepare` is pure. -/
theorem buildPrepare (r w k t : ℕ) :
    PureBuilder (fun s : DagState WireExpr S F => s.buildPrepare r w k t) :=
  of_eq fun _ => by simp [DagState.buildPrepare]

/-- `DagState.buildFetchRaw` is pure. -/
theorem buildFetchRaw (w ticks : ℕ) (L : ClockLeaves) :
    PureBuilder (fun s : DagState WireExpr SubstExpr AugFamily => s.buildFetchRaw w ticks L) := by
  choose _ _ hroute using @buildRouteValues SubstExpr
  exact of_eq fun _ => by
    simp [DagState.buildFetchRaw, DagState.buildCompactLookup, DagState.buildInstructionDecoder,
      hroute]

/-- `DagState.buildFetchRowsRaw` is pure. -/
theorem buildFetchRowsRaw (w k ticks : ℕ) (L : ClockLeaves) :
    PureBuilder (fun s : DagState WireExpr SubstExpr AugFamily =>
      s.buildFetchRowsRaw w k ticks L) := by
  choose _ _ hfetch using buildFetchRaw
  exact of_eq fun _ => by simp [DagState.buildFetchRowsRaw, hfetch]

/-- `DagState.buildJointRaw` is pure. -/
theorem buildJointRaw (r w : ℕ) (L : ClockLeaves) :
    PureBuilder (fun s : DagState WireExpr S F => s.buildJointRaw r w L) :=
  of_eq fun _ => by simp [DagState.buildJointRaw]

/-- `DagState.buildAfterFetch` is pure. -/
theorem buildAfterFetch (a q n t rom c : ℕ) :
    PureBuilder (fun s : DagState WireExpr S F => s.buildAfterFetch a q n t rom c) :=
  of_eq fun _ => by simp [DagState.buildAfterFetch]

private theorem buildActionClockRaw (r w k t : ℕ) (L : ClockLeaves) :
    PureBuilder (fun s : DagState WireExpr SubstExpr AugFamily =>
      s.buildActionClockRaw r w k t L) := by
  choose _ _ hshift using @buildShiftRows SubstExpr AugFamily
  choose _ _ hprep using @buildPrepare SubstExpr AugFamily
  choose _ _ hfetch using buildFetchRowsRaw
  choose _ _ hjoint using @buildJointRaw SubstExpr AugFamily
  choose _ _ hafter using @buildAfterFetch SubstExpr AugFamily
  exact of_eq fun _ => by
    simp [DagState.buildActionClockRaw, hshift, hprep, hfetch, hjoint, hafter]

/-- `DagState.buildRowAux` is pure. -/
theorem buildRowAux (rowW slotW t : ℕ) :
    PureBuilder (fun s : DagState WireExpr S F => s.buildRowAux rowW slotW t) := by
  choose _ _ hshift using @buildShiftRows S F
  choose _ _ hjoin using @buildJoin S F
  exact of_eq fun _ => by simp [DagState.buildRowAux, hshift, hjoin]

/-- `DagState.buildEventCircuitryRaw` is pure. -/
theorem buildEventCircuitryRaw (r w k t : ℕ) (L : ClockLeaves) :
    PureBuilder (fun s : DagState WireExpr SubstExpr AugFamily =>
      s.buildEventCircuitryRaw r w k t L) := by
  choose _ _ hclock using buildActionClockRaw
  choose _ _ hrow using @buildRowAux SubstExpr AugFamily
  choose _ _ hjoin using @buildJoin SubstExpr AugFamily
  exact of_eq fun _ => by
    simp [DagState.buildEventCircuitryRaw, DagState.buildComparisonBankRaw,
      DagState.buildEmitRowRaw, hclock, hrow, hjoin]

/-- `DagState.buildAttachWriterInput` is pure. -/
theorem buildAttachWriterInput (x y n orig writ : ℕ) :
    PureBuilder (fun s : DagState WireExpr S F => s.buildAttachWriterInput x y n orig writ) :=
  of_eq fun _ => by simp [DagState.buildAttachWriterInput]

end

end Cslib.Circuits.Boolean.PureBuilder

/-! ### The augmented public circuit as a DAG -/

namespace Cslib.WordRAM.RegisterTrace.Compiler

open Circuits Circuits.Boolean Circuits.Boolean.DagState
open BinaryChoice Jobs Jobs.Writer PublicControl RowAdjacency
open PublicWiring PublicBuses OutputBuses PublicClock EventOutput PublicCount

/-- The index of the advice substitution node in `augmentedDagSlice` and `augmentedDag`, after the
`102 + 68 * d` nodes of the public clock's event circuitry and the two pin wirings of its memory
check, where `d` is the sorting depth of the batch lookup. -/
def augmentedDagAdviceSubIdx {r : ℕ} (t : ℕ) (p : List (Instruction .exact r)) : ℕ :=
  104 + 68 * batchLookupCircuit.depth t (pcBits p.length)

section AugmentedDag

variable (emit : EventOutput.Family) (addr : AddressFamily)
  (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
  (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r))

/-- The DAG that `DagState.buildAugmentedGraphRaw` builds for program `p` from program counter
`pc`, with the advice of the public clock's memory check read from the slice
`(adviceLen, base, addrs, vals)`. On the whole advice list it is `augmentedDag`, which realizes
`PublicCount.augmentedGraphCircuit`. -/
def augmentedDagSlice (pc : ℕ) (dst : Fin 23) (adviceLen base : ℕ) (addrs vals : List ℕ) :
    Dag WireExpr SubstExpr AugFamily :=
  let W := w + 1
  (buildAugmentedGraphRaw
    (ClockLeaves.ofFamilies emit addr sel cmp family alu W (busWidth r W pc t) p)
    (ClockLeaves.ofFamilies emit addr sel cmp family alu W (busWidth 40 W 0 (writerTicks W n t))
      (writerInstructions dst))
    r w n t pc adviceLen base addrs vals).1

/-- The DAG of `PublicCount.augmentedGraphCircuit` from registers `s` with the whole advice list
`advice`. -/
def augmentedDag (s : Registers r) (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) : Dag WireExpr SubstExpr AugFamily :=
  augmentedDagSlice emit addr sel cmp family alu w n t p s.pc dst
    advice.length 0 (advice.map (·.1.val)) (advice.map (·.2.val))

/-- Every `augmentedDagSlice` has its children before their parents and bounded wires, and its
node count is `247` plus `68` per level of the two batch lookups and `39` per level of the two
memory sorters. Its root realizes `EventOutput.attachWriter` of the public clock checked against
the advice slice, the writer's clock and the writer's memory check. -/
theorem augmentedDagSlice_spec (pc : ℕ) (dst : Fin 23) (h : WriterFits r (w + 1) n t)
    (adviceLen base : ℕ) (addrs vals : List ℕ) :
    let W := w + 1
    let D := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen base addrs vals
    (D.ChildrenEarlier ∧ D.WiresBounded ∧ D.root < D.nodes.length ∧
      D.nodes.length = 247 + 68 * batchLookupCircuit.depth t (pcBits p.length) +
        39 * Nat.clog 2 (adviceLen + t) +
        68 * batchLookupCircuit.depth (writerTicks W n t) (pcBits (writerInstructions dst).length) +
        39 * Nat.clog 2 ((t * 3 + writerTicks W n t) + StreamPipeline.bitCount W n t)) ∧
    D.Realizes D.root (attachWriter
      (((Circuit.id signature (t * ((r + 2) * 1) + t * outputWidth W)).append
        (((Probe.traceCheck (Nat.clog 2 (adviceLen + t)) (W + 1) W).comp (substituteCircuit
          (DagWires.adviceSubstSliceSources (W + 1) W adviceLen t base addrs vals))).comp
          (Circuit.wiring signature (probePins (t * ((r + 2) * 1)) t W)))).comp
        (EventOutput.circuitry emit addr sel cmp family alu W (busWidth r W pc t) t
          (word_le_busWidth _ _ _ _) p))
      (writerClock emit addr sel cmp family alu W n t dst) []
      (writerSourceIndex r W t) (writerSource r W t h.writerInput_le)
      (writerReadAddress r W n t h)) := by
  dsimp only [augmentedDagSlice, buildAugmentedGraphRaw, buildAttachWriterInput]
  set W := w + 1
  set u := writerTicks W n t
  set nReads := StreamPipeline.bitCount W n t
  have h1 := buildEventCircuitryRaw_spec empty_valid emit addr sel cmp family alu
    W (busWidth r W pc t) t (word_le_busWidth _ _ _ _) p
  generalize (empty : DagState WireExpr SubstExpr AugFamily).buildEventCircuitryRaw r W _ t _ =
    clock at h1 ⊢
  obtain ⟨-, v1, hclock, hlen1⟩ := h1
  have h2 := buildCheckMemorySlice_spec v1 adviceLen base addrs vals hclock
  generalize clock.1.buildCheckMemorySlice _ _ t W adviceLen base _ _ clock.2 = checked at h2 ⊢
  obtain ⟨v2, horig, hlen2⟩ := h2
  have h3 := buildEventCircuitryRaw_spec v2 emit addr sel cmp family alu
    W (busWidth 40 W 0 u) u (word_le_busWidth _ _ _ _) (writerInstructions dst)
  generalize buildEventCircuitryRaw _ 40 W _ u _ = writerEvent at h3 ⊢
  obtain ⟨e3, v3, hwrit, hlen3⟩ := h3
  dag_push e4 v4 hboth := push_parallel v3 (e3.has horig) hwrit
  dag_push e4' v4' hreads := push_id v4 nReads
  dag_push e4'' v4'' hclkOut := push_parallel v4' (e4'.has hboth) hreads
  dag_push e5 v5 hidOut := push_id v4''
    ((t * ((r + 2) * 1) + t * outputWidth W + 1 + (u * ((40 + 2) * 1) + u * outputWidth W)) +
      nReads)
  dag_push e6 v6 hwIn := push_wire v5
    (DagWires.writerInputsExpr (t * 3) _ _ u w (DagWires.writerSourceExpr r W t)) _
    (DagWires.eval_writerInputsExpr (writerSourceIndex r W t)
      (DagWires.eval_writerSourceExpr r W t))
  have h7 := buildAugmentedWriterCheck_spec (w := w) v6 (t * 3) u nReads []
    (writerSource r W t h.writerInput_le) (DagWires.writerSourceExpr r W t)
    (DagWires.eval_writerSourceExpr r W t) (writerReadAddress r W n t h) (writerBase r W t)
    (fun _ => rfl)
  generalize buildAugmentedWriterCheck (w := w) _ _ u nReads [] _ _ = check at h7 ⊢
  obtain ⟨e7, v7, hwChk, hlen7⟩ := h7
  dag_push e8 v8 hchk := push_comp v7 (e7.has hwIn) hwChk
  dag_push e9 v9 happ := push_append v8 ((chain_ext [e6, e7, e8]).has hidOut) hchk
  obtain ⟨v10, hroot⟩ := push_comp v9 ((chain_ext [e5, e6, e7, e8, e9]).has hclkOut) happ
  refine ⟨⟨v10.1, toDag_wiresBounded v10.2 _, hroot.lt_length, ?_⟩, toDag_realizes hroot _⟩
  simp only [toDag, push_length, List.length_nil, Nat.zero_add, empty, nReads, u, W]
    at hlen1 hlen3 hlen7 ⊢
  omega

/-- `augmentedDag` realizes `PublicCount.augmentedGraphCircuit`, so its root has the gate code of
that circuit. -/
theorem augmentedDag_realizes (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (h : WriterFits r (w + 1) n t) :
    let D := augmentedDag emit addr sel cmp family alu w n t p s advice dst
    D.Realizes D.root
      (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h) := by
  have hs := (augmentedDagSlice_spec emit addr sel cmp family alu w n t p s.pc dst h
    advice.length 0 (advice.map (·.1.val)) (advice.map (·.2.val))).2
  rw [DagWires.adviceSubstSliceSources_full] at hs
  exact hs

/-- The index of the advice substitution node returned by `DagState.buildAugmentedGraphRaw` is
`augmentedDagAdviceSubIdx`. -/
theorem buildAugmentedGraphRaw_subIdx (pc : ℕ) (dst : Fin 23)
    (adviceLen base : ℕ) (addrs vals : List ℕ) :
    let W := w + 1
    (buildAugmentedGraphRaw
      (ClockLeaves.ofFamilies emit addr sel cmp family alu W (busWidth r W pc t) p)
      (ClockLeaves.ofFamilies emit addr sel cmp family alu W (busWidth 40 W 0 (writerTicks W n t))
        (writerInstructions dst))
      r w n t pc adviceLen base addrs vals).2 =
      augmentedDagAdviceSubIdx t p := by
  dsimp only [buildAugmentedGraphRaw, buildCheckMemorySlice, buildAdviceTraceCheckSlice,
    augmentedDagAdviceSubIdx]
  have h1 := (buildEventCircuitryRaw_spec empty_valid emit addr sel cmp family alu
    (w + 1) (busWidth r (w + 1) pc t) t (word_le_busWidth r (w + 1) pc t) p).2.2.2
  simp only [push_index, push_length, empty, List.length_nil, Nat.zero_add] at h1 ⊢
  omega

end AugmentedDag

end Cslib.WordRAM.RegisterTrace.Compiler
