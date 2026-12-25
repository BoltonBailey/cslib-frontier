/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.FreeWindowWriter
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordAddresses
public import CslibFrontier.Computability.WordRAM.Trace.AugmentedFreeSitesPolyTime
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagAugmentedBounds
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagUpstream
public import CslibFrontier.Computability.WordRAM.Trace.ProcessorSlotBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Computability.WordRAM.Trace.CircuitDagAugmentedGraphPolyTime
import CslibFrontier.Computability.WordRAM.Trace.CircuitDagGateDescPolyTime
import CslibFrontier.Computability.WordRAM.Trace.CircuitDagSortBuilderPolyTime
import CslibFrontier.Computability.WordRAM.Trace.CircuitDagUpstreamPolyTime
import CslibFrontier.Tactic.OptionMatch
import CslibFrontier.Tactic.PolyTime

/-!
# The free input of the augmented verifier diagram in polynomial time

The local verifier reads the initial memory `RecordWords.NativeLinked.freeDiagramInput` of
`augmentedFreeDiagram` one lane at a time, from the window record `FreeWindowParams` of the lane.
This file gives the evaluator `evalAugFreeInput` of one cell of that memory from the record, and
shows that it runs in polynomial time.

The memory comes in bands: the links between the gates of the augmented public circuit, the links
of the stream bits, the self-links of the free exterior sites, zeros, the template literals of the
checker and processor rows, and the query words. The evaluator reads the sizes of the bands from
the cache of the circuit DAG `augmentedDagSlice` on the empty advice slice. Three bands need
queries on that DAG, which it answers with three sliced oracles: the bounded queries
`pairWordsBounded`, `terminalPortBounded` and `gateDescBounded` on `augmentedDagSlice`, run with
the global budgets `augOutSteps`, `augPreCap` and `augPreSteps` of `CircuitDagAugmentedBounds`.
The pair words of the links and the gates of the template literals are read on the two advice
slices of the record and the terminal ports on the empty slice, so the record holds only the
advice that its window needs. That the evaluator gives `freeDiagramInput` on the window is not
proved here.

## Main definitions

* `DagPolyTime.augSliceGateDesc`, `DagPolyTime.augSliceTerminalPort`,
  `DagPolyTime.augSlicePairWords`: the sliced oracles.
* `evalAugFreeInput`: one cell of the free input, from the bands `evalAugBand1`, `evalAugBand2`,
  `evalAugBand3` and `evalAugBand5`.

## Main results

* `evalAugFreeInput_polyTime`: the evaluator is polynomial-time in the two headers, the window
  record encoded by `eFreeWindowParamsBin` and the cell.
-/

public section

/-! ### The sliced oracles -/

namespace Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime

open Circuits.Boolean Turing.MultiTapeTM ComputableInPolyTime
open Jobs PublicCount

section Oracles

variable (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
  (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
  (family : PublicControl.Family) (alu : ExactArithmetic.Family)
  {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)
  (adviceLen base : ℕ) (addrs vals : List ℕ)

/-- The gate-description query `gateDescBounded` on the root of `augmentedDagSlice`, with the
output-descent budget `augOutSteps` and the node count as fuel. -/
@[expose] def augSliceGateDesc (g : ℕ) : Option (Circuits.Boolean.Op × List ℕ) :=
  let W := w + 1
  let origL := ClockLeaves.ofFamilies emit addr sel cmp family alu W
    (RowAdjacency.busWidth r W pc t) p
  let writL := ClockLeaves.ofFamilies emit addr sel cmp family alu W
    (RowAdjacency.busWidth 40 W 0 (writerTicks W n t)) (writerInstructions dst)
  let D := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen base addrs vals
  gateDescBounded D D.cache (augOutSteps origL writL w n t adviceLen) D.nodes.length D.root g

/-- The terminal-port query `terminalPortBounded` on the root of `augmentedDagSlice`, with the
input-member query `AugFamily.inputMembersBounded`, the budgets `augOutSteps`, `augPreCap` and
`augPreSteps` and the search budget `augRemBound`. -/
@[expose] def augSliceTerminalPort (wireCount wire : ℕ) : Option ℕ :=
  let W := w + 1
  let origL := ClockLeaves.ofFamilies emit addr sel cmp family alu W
    (RowAdjacency.busWidth r W pc t) p
  let writL := ClockLeaves.ofFamilies emit addr sel cmp family alu W
    (RowAdjacency.busWidth 40 W 0 (writerTicks W n t)) (writerInstructions dst)
  let D := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen base addrs vals
  terminalPortBounded AugFamily.inputMembersBounded D D.cache D.allGates
    (augOutSteps origL writL w n t adviceLen) (augPreCap origL writL r w n t pc adviceLen)
    (augPreSteps origL writL r w n t pc adviceLen) (augRemBound origL writL r w n t pc adviceLen)
    D.root wireCount wire

/-- The pair-word query `pairWordsBounded` on the root of `augmentedDagSlice`, with the
input-member query `AugFamily.inputMembersBounded`, the budgets `augOutSteps`, `augPreCap` and
`augPreSteps` and the search budget `augRemBound`. -/
@[expose] def augSlicePairWords (inp wireCount k : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  let W := w + 1
  let origL := ClockLeaves.ofFamilies emit addr sel cmp family alu W
    (RowAdjacency.busWidth r W pc t) p
  let writL := ClockLeaves.ofFamilies emit addr sel cmp family alu W
    (RowAdjacency.busWidth 40 W 0 (writerTicks W n t)) (writerInstructions dst)
  let D := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen base addrs vals
  pairWordsBounded AugFamily.inputMembersBounded D D.cache D.allGates
    (augOutSteps origL writL w n t adviceLen) (augPreCap origL writL r w n t pc adviceLen)
    (augPreSteps origL writL r w n t pc adviceLen) (augRemBound origL writL r w n t pc adviceLen)
    inp D.root wireCount k

end Oracles

section OraclesPolyTime

variable (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
  (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
  (family : PublicControl.Family) (alu : ExactArithmetic.Family)
  {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23)
  {γ : Type} {encIn : γ ↪ List Bool} {w n t pc adviceLen base : γ → ℕ} {addrs vals : γ → List ℕ}
  (hw : ComputableInPolyTime w encIn encUnary) (hn : ComputableInPolyTime n encIn encNat)
  (ht : ComputableInPolyTime t encIn encNat) (hpc : ComputableInPolyTime pc encIn encNat)

include hw hn ht hpc

-- The leaves of the two clocks of `augmentedDagSlice`.
private theorem augmentedClockLeaves_polyTime :
    ComputableInPolyTime (fun x => ClockLeaves.ofFamilies emit addr sel cmp family alu
      (w x + 1) (RowAdjacency.busWidth r (w x + 1) (pc x) (t x)) p) encIn eClockLeaves ∧
    ComputableInPolyTime (fun x => ClockLeaves.ofFamilies emit addr sel cmp family alu
      (w x + 1) (RowAdjacency.busWidth 40 (w x + 1) 0 (writerTicks (w x + 1) (n x) (t x)))
      (writerInstructions dst)) encIn eClockLeaves := by
  have hW := unary_add' hw (const 1)
  have hu := writerTicks_polyTime (unary_to_binary.comp hW) hn ht
  exact ⟨clockLeaves_ofFamilies_polyTime emit addr sel cmp family alu p hW
      (RowAdjacency.busWidth_polyTime (const r) hW hpc ht),
    clockLeaves_ofFamilies_polyTime emit addr sel cmp family alu (writerInstructions dst) hW
      (RowAdjacency.busWidth_polyTime (const 40) hW (const 0) hu)⟩

variable (hadv : ComputableInPolyTime adviceLen encIn encNat)
  (hbase : ComputableInPolyTime base encIn encNat)
  (haddrs : ComputableInPolyTime addrs encIn (encList encNat))
  (hvals : ComputableInPolyTime vals encIn (encList encNat))

include hadv hbase haddrs hvals

/-- `augSliceGateDesc` is polynomial-time, with `w` in unary and the other numbers and the
advice slice in binary. -/
private theorem augSliceGateDesc_polyTime {g : γ → ℕ} (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime
      (fun x => augSliceGateDesc emit addr sel cmp family alu (w x) (n x) (t x) p (pc x) dst
        (adviceLen x) (base x) (addrs x) (vals x) (g x))
      encIn (encOption encGate) := by
  unfold augSliceGateDesc
  obtain ⟨ho, hwr⟩ := augmentedClockLeaves_polyTime emit addr sel cmp family alu p dst hw hn ht hpc
  have hD := augmentedDagSlice_polyTime emit addr sel cmp family alu p dst hw hn ht hpc hadv hbase
    haddrs hvals
  exact gateDescBounded_polyTime hD (dag_cache_polyTime hD)
    (augOutSteps_polyTime (unary_to_binary.comp (eClockLeaves_progLen_polyTime ho))
      (unary_to_binary.comp (eClockLeaves_progLen_polyTime hwr)) (unary_to_binary.comp hw) hn ht
      hadv)
    (dag_nodes_length_polyTime hD) (eAugDag_root_polyTime hD) hg

/-- `augSliceTerminalPort` is polynomial-time, with `w` in unary and the other numbers and the
advice slice in binary. -/
private theorem augSliceTerminalPort_polyTime {wireCount wire : γ → ℕ}
    (hwc : ComputableInPolyTime wireCount encIn encNat)
    (hwire : ComputableInPolyTime wire encIn encNat) :
    ComputableInPolyTime
      (fun x => augSliceTerminalPort emit addr sel cmp family alu (w x) (n x) (t x) p (pc x) dst
        (adviceLen x) (base x) (addrs x) (vals x) (wireCount x) (wire x))
      encIn (encOption encNat) := by
  unfold augSliceTerminalPort
  obtain ⟨ho, hwr⟩ := augmentedClockLeaves_polyTime emit addr sel cmp family alu p dst hw hn ht hpc
  have hD := augmentedDagSlice_polyTime emit addr sel cmp family alu p dst hw hn ht hpc hadv hbase
    haddrs hvals
  exact terminalPortBounded_polyTime hD (dag_cache_polyTime hD) (dag_allGates_polyTime hD)
    (augOutSteps_polyTime (unary_to_binary.comp (eClockLeaves_progLen_polyTime ho))
      (unary_to_binary.comp (eClockLeaves_progLen_polyTime hwr)) (unary_to_binary.comp hw) hn ht
      hadv)
    (augPreCap_polyTime ho hwr (const r) hw hn ht hpc hadv)
    (augPreSteps_polyTime ho hwr (const r) hw hn ht hpc hadv)
    (augRemBound_polyTime ho hwr (const r) hw hn ht hpc hadv) (eAugDag_root_polyTime hD) hwc hwire

/-- `augSlicePairWords` is polynomial-time, with `w` in unary and the other numbers and the
advice slice in binary. -/
private theorem augSlicePairWords_polyTime {inp wireCount k : γ → ℕ}
    (hinp : ComputableInPolyTime inp encIn encNat)
    (hwc : ComputableInPolyTime wireCount encIn encNat)
    (hk : ComputableInPolyTime k encIn encNat) :
    ComputableInPolyTime
      (fun x => augSlicePairWords emit addr sel cmp family alu (w x) (n x) (t x) p (pc x) dst
        (adviceLen x) (base x) (addrs x) (vals x) (inp x) (wireCount x) (k x))
      encIn (encOption (encProd encNat (encProd encNat (encProd encNat encNat)))) := by
  unfold augSlicePairWords
  obtain ⟨ho, hwr⟩ := augmentedClockLeaves_polyTime emit addr sel cmp family alu p dst hw hn ht hpc
  have hD := augmentedDagSlice_polyTime emit addr sel cmp family alu p dst hw hn ht hpc hadv hbase
    haddrs hvals
  exact pairWordsBounded_polyTime hD (dag_cache_polyTime hD) (dag_allGates_polyTime hD)
    (augOutSteps_polyTime (unary_to_binary.comp (eClockLeaves_progLen_polyTime ho))
      (unary_to_binary.comp (eClockLeaves_progLen_polyTime hwr)) (unary_to_binary.comp hw) hn ht
      hadv)
    (augPreCap_polyTime ho hwr (const r) hw hn ht hpc hadv)
    (augPreSteps_polyTime ho hwr (const r) hw hn ht hpc hadv)
    (augRemBound_polyTime ho hwr (const r) hw hn ht hpc hadv) hinp (eAugDag_root_polyTime hD) hwc
    hk

end OraclesPolyTime

end Cslib.WordRAM.RegisterTrace.Compiler.DagPolyTime

/-! ### The evaluator -/

namespace Cslib.WordRAM.Probe.NativeTraceCheck

open Circuits.Boolean Turing.MultiTapeTM ComputableInPolyTime
open RegisterTrace RegisterTrace.Jobs RegisterTrace.Jobs.Writer RegisterTrace.Jobs.CheckerPins
open RegisterTrace.Compiler RegisterTrace.Compiler.PublicCount RegisterTrace.Compiler.EventOutput
open RegisterTrace.Compiler.DagPolyTime
open Circuits.Arithmetic.ParseTable.RecordWords
open Circuits.Arithmetic.ParseTable.NativeLocalJob (FreeWindowParams eFreeWindowParamsBin
  eFreeWindowParamsBin_w_polyTime eFreeWindowParamsBin_n_polyTime eFreeWindowParamsBin_t_polyTime
  eFreeWindowParamsBin_pc_polyTime eFreeWindowParamsBin_origStartRow_polyTime
  eFreeWindowParamsBin_adviceLen_polyTime eFreeWindowParamsBin_R_polyTime
  eFreeWindowParamsBin_sz_polyTime eFreeWindowParamsBin_first_polyTime
  eFreeWindowParamsBin_baseL_polyTime eFreeWindowParamsBin_addrsL_polyTime
  eFreeWindowParamsBin_valsL_polyTime eFreeWindowParamsBin_baseG_polyTime
  eFreeWindowParamsBin_addrsG_polyTime eFreeWindowParamsBin_valsG_polyTime
  eFreeWindowParamsBin_querySlice_polyTime)

section Evaluator

/-- Component `q` of a 4-tuple, for `q ∈ {0, 1, 2, 3}`, and the last component for `q > 3`. -/
@[expose] def pickPairWord (tup : ℕ × ℕ × ℕ × ℕ) (q : ℕ) : ℕ :=
  let (a, b, c, d) := tup
  if q = 0 then a else if q = 1 then b else if q = 2 then c else d

/-- Band 2 of the free input, the stream links: cell `a` holds a coordinate of either the
output pin of stream bit `i` in the checker rows or its slot in the processor rows. -/
@[expose] def evalAugBand2 (r checkerHdrLen procHdrLen : ℕ) (x : FreeWindowParams)
    (inputs Csize Lcount checkerCount a : ℕ) : ℕ :=
  let W := x.w + 1
  let i := (a - 8 * Lcount) / 4
  let slot :=
    if (a / 2) % 2 = 0 then
      let o1 := x.t * ((r + 2) * 1)
      let f1 := x.t * outputWidth W
      let u := writerTicks W x.n x.t
      let o2 := u * ((40 + 2) * 1)
      let f2 := u * outputWidth W
      PackedAddress.address x.n checkerHdrLen
        (inputs + Csize + ((o1 + f1 + 1) + (o2 + f2) + i)) 10
    else
      (checkerCount + i / (x.n / 8),
        processorSlotPrefixLength procHdrLen x.n + 2 * (i % (x.n / 8)) + 1)
  if a % 2 = 0 then slot.1 else slot.2

variable (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
  (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
  (family : PublicControl.Family) (alu : ExactArithmetic.Family)
  {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23)

/-- Band 1 of the free input, the internal consumer links: cell `a` holds a coordinate of the
endpoint of word `(a / 2) % 4` of the pair words of consumer `a / 8`, read from the link slice
of the record. -/
@[expose] def evalAugBand1 (checkerHdrLen : ℕ) (x : FreeWindowParams) (inputs wireCount a : ℕ) :
    ℕ :=
  let raw := match augSlicePairWords emit addr sel cmp family alu x.w x.n x.t p x.pc dst
      x.adviceLen x.baseL x.addrsL x.valsL inputs wireCount (a / 8) with
    | some tup => pickPairWord tup ((a / 2) % 4)
    | none => 0
  let slot := PackedAddress.endpoint x.n checkerHdrLen raw
  if a % 2 = 0 then slot.1 else slot.2

/-- Band 3 of the free input, the self-links of the free exterior sites: cell `a` holds a
coordinate of the terminal port of an input or gate, read on the empty advice slice, or of the
pin of a free input or free output. -/
@[expose] def evalAugBand3 (checkerHdrLen : ℕ) (x : FreeWindowParams)
    (inputs Csize wireCount links freeIn a : ℕ) : ℕ :=
  let W := x.w + 1
  let idx := a / 4 - links
  let slot :=
    if idx < inputs + Csize then
      let raw := (augSliceTerminalPort emit addr sel cmp family alu x.w x.n x.t p x.pc dst
        x.adviceLen 0 [] [] wireCount idx).getD 0
      PackedAddress.endpoint x.n checkerHdrLen raw
    else if idx < (inputs + Csize) + freeIn then
      let inIdx := augmentedFreeInputAt r W x.n x.t x.pc (idx - (inputs + Csize))
      PackedAddress.address x.n checkerHdrLen inIdx 9
    else
      let outIdx := augmentedFreeOutputAt r W x.n x.t (idx - ((inputs + Csize) + freeIn))
      PackedAddress.address x.n checkerHdrLen (inputs + Csize + outIdx) 10
  if a % 2 = 0 then slot.1 else slot.2

/-- Band 5 of the free input, the template literals of the checker and processor rows. A cell of
a processor row is `processorRowLiteral`. A checker row holds its header bits, then twelve cells
for each of its vertices `v`: a one, the eight bits of the local truth table of `v`, its input
pin and its output pin (zero where `v` has none) and a zero; the cells after the last vertex are
zero. The truth table is the `Kind.mask` that `circuitKind` gives `v`: `Kind.copyOutput` for an
input, `Kind.gate` of its opcode for a gate, read from the gate slice of the record,
`Kind.copyBoundary` for an output and `Kind.junction` for a link. -/
@[expose] def evalAugBand5 (checkerHdr procHdr : List Bool) (x : FreeWindowParams)
    (inputs Csize wireCount V checkerCount litBase a : ℕ) : ℕ :=
  let W := x.w + 1
  let headLen := checkerHdr.length
  let cap := x.n / 24
  let rel := a - litBase
  let row := rel / x.n
  let col := rel % x.n
  if checkerCount ≤ row then
    (processorRowLiteral procHdr x.n col).toNat
  else if col < headLen then
    (checkerHdr.getD col false).toNat
  else
    let off := col - headLen
    let localIdx := off / 12
    let f := off % 12
    let v := row * cap + localIdx
    if localIdx < cap ∧ v < V then
      if f = 0 then 1
      else if f ≤ 8 then
        let mask :=
          if v < inputs then Kind.copyOutput.mask
          else if v < inputs + Csize then
            match augSliceGateDesc emit addr sel cmp family alu x.w x.n x.t p x.pc dst x.adviceLen
                x.baseG x.addrsG x.valsG (v - inputs) with
            | some (op, _) => (Kind.gate op).mask
            | none => 0
          else if v < wireCount then Kind.copyBoundary.mask
          else Kind.junction.mask
        (mask.testBit (f - 1)).toNat
      else if f = 9 then
        if v < inputs then
          ((augmentedInputPin r W x.n x.t x.pc x.origStartRow v).getD false).toNat
        else 0
      else if f = 10 then
        if inputs + Csize ≤ v ∧ v < wireCount then
          ((augmentedOutputPin r W x.n x.t (v - (inputs + Csize))).getD false).toNat
        else 0
      else 0
    else 0

/-- One cell `a` of the free input of the augmented verifier diagram, evaluated from the headers
of the checker and processor rows and the window record `x` of a lane. The sizes of the bands are
read from the cache of `augmentedDagSlice` on the empty advice slice, and the cell from the band
it lies in: bands 1, 3 and 5 query the sliced oracles, band 6 reads the query slice of the record,
and band 4 and the cells after band 6 are zero. -/
@[expose] def evalAugFreeInput (checkerHdr procHdr : List Bool) (x : FreeWindowParams) (a : ℕ) :
    ℕ :=
  let W := x.w + 1
  let D0 := augmentedDagSlice emit addr sel cmp family alu x.w x.n x.t p x.pc dst x.adviceLen
    0 [] []
  let K0 := D0.cache
  let inputs := augmentedInputWidth r W x.n x.t x.pc
  let outputs := K0.outputCount D0.root
  let Csize := K0.size D0.root
  let Lcount := K0.arity D0.root + outputs
  let wireCount := inputs + Csize + outputs
  let V := wireCount + Lcount
  let cap := x.n / 24
  let checkerCount := (V + cap - 1) / cap
  let links := 2 * Lcount + StreamPipeline.bitCount W x.n x.t
  let freeIn := augmentedFreeInputCount r W x.n x.t x.pc
  let free := augmentedFreeSiteCount r W x.n x.t x.pc Csize
  let litBase := x.R * (2 * x.n - 1) * 6
  let qBase := litBase + x.R * x.n
  if a < 8 * Lcount then
    evalAugBand1 emit addr sel cmp family alu p dst checkerHdr.length x inputs wireCount a
  else if a < 4 * links then
    evalAugBand2 r checkerHdr.length procHdr.length x inputs Csize Lcount checkerCount a
  else if a < 4 * (links + free) then
    evalAugBand3 emit addr sel cmp family alu p dst checkerHdr.length x inputs Csize wireCount
      links freeIn a
  else if a < litBase then
    0
  else if a < qBase then
    evalAugBand5 emit addr sel cmp family alu p dst checkerHdr procHdr x inputs Csize wireCount V
      checkerCount litBase a
  else if a < qBase + counterSpan (x.n * 2) x.sz x.n then
    x.querySlice.getD (a - max x.first qBase) 0
  else 0

end Evaluator

/-! ### The evaluator in polynomial time -/

section PolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

attribute [local fun_prop] binary_add' binary_sub' binary_mul' binary_div' binary_mod' binary_lt'
  binary_le' binary_max' augmentedFreeInputAt_polyTime augmentedFreeOutputAt_polyTime
  augmentedFreeInputCount_polyTime augmentedFreeSiteCount_polyTime augmentedInputWidth_polyTime
  augmentedInputPin_polyTime augmentedOutputPin_polyTime binary_testBit_binary

@[local fun_prop]
private theorem boolToNat_polyTime {b : γ → Bool} (hb : ComputableInPolyTime b encIn encBool) :
    ComputableInPolyTime (fun x => (b x).toNat) encIn encNat :=
  unary_to_binary.comp (bool_toUnary.comp hb)

@[local fun_prop]
private theorem pickPairWord_polyTime {tup : γ → ℕ × ℕ × ℕ × ℕ} {q : γ → ℕ}
    (htup : ComputableInPolyTime tup encIn
      (encProd encNat (encProd encNat (encProd encNat encNat))))
    (hq : ComputableInPolyTime q encIn encNat) :
    ComputableInPolyTime (fun x => pickPairWord (tup x) (q x)) encIn encNat := by
  polytime [pickPairWord]

@[local fun_prop]
private theorem packedAddress_polyTime {n head v f : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encNat) (hh : ComputableInPolyTime head encIn encNat)
    (hv : ComputableInPolyTime v encIn encNat) (hf : ComputableInPolyTime f encIn encNat) :
    ComputableInPolyTime (fun x => PackedAddress.address (n x) (head x) (v x) (f x))
      encIn (encProd encNat encNat) := by
  unfold PackedAddress.address; fun_prop

@[local fun_prop]
private theorem packedEndpoint_polyTime {n head raw : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encNat) (hh : ComputableInPolyTime head encIn encNat)
    (hraw : ComputableInPolyTime raw encIn encNat) :
    ComputableInPolyTime (fun x => PackedAddress.endpoint (n x) (head x) (raw x))
      encIn (encProd encNat encNat) := by
  unfold PackedAddress.endpoint; fun_prop

section Bands

variable (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
  (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
  (family : PublicControl.Family) (alu : ExactArithmetic.Family)
  {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23)
  {x : γ → FreeWindowParams} (hx : ComputableInPolyTime x encIn eFreeWindowParamsBin)

include hx

private theorem evalAugBand1_polyTime {chkLen inputs wireCount a : γ → ℕ}
    (hchkLen : ComputableInPolyTime chkLen encIn encNat)
    (hinp : ComputableInPolyTime inputs encIn encNat)
    (hwc : ComputableInPolyTime wireCount encIn encNat)
    (ha : ComputableInPolyTime a encIn encNat) :
    ComputableInPolyTime
      (fun z => evalAugBand1 emit addr sel cmp family alu p dst (chkLen z) (x z) (inputs z)
        (wireCount z) (a z)) encIn encNat := by
  have hopt := augSlicePairWords_polyTime emit addr sel cmp family alu p dst
    (eFreeWindowParamsBin_w_polyTime hx)
    (eFreeWindowParamsBin_n_polyTime hx)
    (eFreeWindowParamsBin_t_polyTime hx)
    (eFreeWindowParamsBin_pc_polyTime hx)
    (eFreeWindowParamsBin_adviceLen_polyTime hx)
    (eFreeWindowParamsBin_baseL_polyTime hx)
    (eFreeWindowParamsBin_addrsL_polyTime hx)
    (eFreeWindowParamsBin_valsL_polyTime hx) hinp hwc (binary_div' ha (const 8))
  have hn := eFreeWindowParamsBin_n_polyTime hx
  dsimp only [evalAugBand1]
  option_match_to_elim
  polytime

private theorem evalAugBand2_polyTime {chkLen procLen inputs Csize Lcount checkerCount a : γ → ℕ}
    (hchkLen : ComputableInPolyTime chkLen encIn encNat)
    (hprocLen : ComputableInPolyTime procLen encIn encNat)
    (hinp : ComputableInPolyTime inputs encIn encNat)
    (hC : ComputableInPolyTime Csize encIn encNat) (hL : ComputableInPolyTime Lcount encIn encNat)
    (hChk : ComputableInPolyTime checkerCount encIn encNat)
    (ha : ComputableInPolyTime a encIn encNat) :
    ComputableInPolyTime
      (fun z => evalAugBand2 r (chkLen z) (procLen z) (x z) (inputs z) (Csize z) (Lcount z)
        (checkerCount z) (a z)) encIn encNat := by
  have hw := unary_succ_binary (eFreeWindowParamsBin_w_polyTime hx)
  have hn := eFreeWindowParamsBin_n_polyTime hx
  have ht := eFreeWindowParamsBin_t_polyTime hx
  dsimp only [evalAugBand2]
  polytime

private theorem evalAugBand3_polyTime {chkLen inputs Csize wireCount links freeIn a : γ → ℕ}
    (hchkLen : ComputableInPolyTime chkLen encIn encNat)
    (hinp : ComputableInPolyTime inputs encIn encNat)
    (hC : ComputableInPolyTime Csize encIn encNat)
    (hwc : ComputableInPolyTime wireCount encIn encNat)
    (hlinks : ComputableInPolyTime links encIn encNat)
    (hfreeIn : ComputableInPolyTime freeIn encIn encNat)
    (ha : ComputableInPolyTime a encIn encNat) :
    ComputableInPolyTime
      (fun z => evalAugBand3 emit addr sel cmp family alu p dst (chkLen z) (x z) (inputs z)
        (Csize z) (wireCount z) (links z) (freeIn z) (a z)) encIn encNat := by
  have hraw := optionGetDWithInput (augSliceTerminalPort_polyTime emit addr sel cmp family alu p
    dst (eFreeWindowParamsBin_w_polyTime hx) (eFreeWindowParamsBin_n_polyTime hx)
    (eFreeWindowParamsBin_t_polyTime hx) (eFreeWindowParamsBin_pc_polyTime hx)
    (eFreeWindowParamsBin_adviceLen_polyTime hx) (const 0) (const (encOut := encList encNat) [])
    (const (encOut := encList encNat) []) hwc (binary_sub' (binary_div' ha (const 4)) hlinks))
    (const 0)
  have hw := unary_succ_binary (eFreeWindowParamsBin_w_polyTime hx)
  have hn := eFreeWindowParamsBin_n_polyTime hx
  have ht := eFreeWindowParamsBin_t_polyTime hx
  have hpc := eFreeWindowParamsBin_pc_polyTime hx
  dsimp only [evalAugBand3]
  simp only [apply_ite Prod.fst, apply_ite Prod.snd]
  repeat' apply ite_decide
  all_goals fun_prop

-- The truth-table mask of gate `g` of `augmentedDagSlice` on the gate slice of the record.
private theorem augSliceGateMask_polyTime {g : γ → ℕ} (hg : ComputableInPolyTime g encIn encNat) :
    ComputableInPolyTime (fun z => match augSliceGateDesc emit addr sel cmp family alu (x z).w
      (x z).n (x z).t p (x z).pc dst (x z).adviceLen (x z).baseG (x z).addrsG (x z).valsG (g z) with
      | some (op, _) => (Kind.gate op).mask
      | none => 0) encIn encNat := by
  have hopt := augSliceGateDesc_polyTime emit addr sel cmp family alu p dst
    (eFreeWindowParamsBin_w_polyTime hx) (eFreeWindowParamsBin_n_polyTime hx)
    (eFreeWindowParamsBin_t_polyTime hx) (eFreeWindowParamsBin_pc_polyTime hx)
    (eFreeWindowParamsBin_adviceLen_polyTime hx) (eFreeWindowParamsBin_baseG_polyTime hx)
    (eFreeWindowParamsBin_addrsG_polyTime hx) (eFreeWindowParamsBin_valsG_polyTime hx) hg
  have hmask : ComputableInPolyTime (fun g : Circuits.Boolean.Op × List ℕ => (Kind.gate g.1).mask)
      encGate encNat :=
    (of_finite (encIn := encOp) (encOut := encNat) fun op => (Kind.gate op).mask).comp
      (fst encOp (encList encNat))
  option_match_to_elim
  polytime

private theorem evalAugBand5_polyTime {chkHdr procHdr : γ → List Bool}
    {inputs Csize wireCount V checkerCount litBase a : γ → ℕ}
    (hchkHdr : ComputableInPolyTime chkHdr encIn encBits)
    (hprocHdr : ComputableInPolyTime procHdr encIn encBits)
    (hinp : ComputableInPolyTime inputs encIn encNat)
    (hC : ComputableInPolyTime Csize encIn encNat)
    (hwc : ComputableInPolyTime wireCount encIn encNat) (hV : ComputableInPolyTime V encIn encNat)
    (hChk : ComputableInPolyTime checkerCount encIn encNat)
    (hlit : ComputableInPolyTime litBase encIn encNat)
    (ha : ComputableInPolyTime a encIn encNat) :
    ComputableInPolyTime
      (fun z => evalAugBand5 emit addr sel cmp family alu p dst (chkHdr z) (procHdr z) (x z)
        (inputs z) (Csize z) (wireCount z) (V z) (checkerCount z) (litBase z) (a z))
      encIn encNat := by
  have hn := eFreeWindowParamsBin_n_polyTime hx
  have hlen := unary_to_binary.comp (length_bits.comp hchkHdr)
  have hgate := augSliceGateMask_polyTime emit addr sel cmp family alu p dst hx (g := fun z =>
    (a z - litBase z) / (x z).n * ((x z).n / 24) +
      ((a z - litBase z) % (x z).n - (chkHdr z).length) / 12 - inputs z) (by fun_prop)
  have hhdr := listGetD_binary (encA := encBool) (encL := encBits) false hchkHdr
    (i := fun z => (a z - litBase z) % (x z).n) (by fun_prop)
  have hw := unary_succ_binary (eFreeWindowParamsBin_w_polyTime hx)
  have ht := eFreeWindowParamsBin_t_polyTime hx
  have hpc := eFreeWindowParamsBin_pc_polyTime hx
  have hstart := eFreeWindowParamsBin_origStartRow_polyTime hx
  dsimp only [evalAugBand5]
  repeat' apply ite_decide
  all_goals fun_prop

end Bands

end PolyTime

/-- **The free input in polynomial time.** For fixed families, program and destination register,
`evalAugFreeInput` is polynomial-time in the two headers, the window record encoded by
`eFreeWindowParamsBin` and a binary cell. -/
theorem evalAugFreeInput_polyTime (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (p : List (Instruction .exact r)) (dst : Fin 23) :
    ComputableInPolyTime
      (fun q : (List Bool × List Bool) × (FreeWindowParams × ℕ) =>
        evalAugFreeInput emit addr sel cmp family alu p dst q.1.1 q.1.2 q.2.1 q.2.2)
      (encProd (encProd encBits encBits) (encProd eFreeWindowParamsBin encNat)) encNat := by
  dsimp only [evalAugFreeInput]
  have hx := (snd (encProd encBits encBits) (encProd eFreeWindowParamsBin encNat)).fst'
  have ha := (snd (encProd encBits encBits) (encProd eFreeWindowParamsBin encNat)).snd'
  have hchk := (fst (encProd encBits encBits) (encProd eFreeWindowParamsBin encNat)).fst'
  have hproc := (fst (encProd encBits encBits) (encProd eFreeWindowParamsBin encNat)).snd'
  have hw := eFreeWindowParamsBin_w_polyTime hx
  have hn := eFreeWindowParamsBin_n_polyTime hx
  have ht := eFreeWindowParamsBin_t_polyTime hx
  have hpc := eFreeWindowParamsBin_pc_polyTime hx
  have hW := unary_succ_binary hw
  have hD := augmentedDagSlice_polyTime emit addr sel cmp family alu p dst hw hn ht hpc
    (eFreeWindowParamsBin_adviceLen_polyTime hx) (const 0) (const (encOut := encList encNat) [])
    (const (encOut := encList encNat) [])
  have hK := dag_cache_polyTime hD
  have hroot := eAugDag_root_polyTime hD
  have hC := dagCache_size_polyTime hK hroot
  have hO := dagCache_outputCount_polyTime hK hroot
  have hL := binary_add' (dagCache_arity_polyTime hK hroot) hO
  have hinp := augmentedInputWidth_polyTime r hW hn ht hpc
  have hwc := binary_add' (binary_add' hinp hC) hO
  have hV := binary_add' hwc hL
  have hChk := binary_div' (binary_sub' (binary_add' hV (binary_div' hn (const 24))) (const 1))
      (binary_div' hn (const 24))
  have hlinks := binary_add' (binary_mul' (const 2) hL) (StreamPipeline.bitCount_polyTime hW hn ht)
  have hlit := binary_mul' (binary_mul' (eFreeWindowParamsBin_R_polyTime hx)
    (binary_sub' (binary_mul' (const 2) hn) (const 1))) (const 6)
  have hchkLen := unary_to_binary.comp (length_bits.comp hchk)
  have hprocLen := unary_to_binary.comp (length_bits.comp hproc)
  refine ite_decide (binary_lt' ha (binary_mul' (const 8) hL))
    (evalAugBand1_polyTime emit addr sel cmp family alu p dst hx hchkLen hinp hwc ha)
    (ite_decide (binary_lt' ha (binary_mul' (const 4) hlinks))
      (evalAugBand2_polyTime hx hchkLen hprocLen hinp hC hL hChk ha)
      (ite_decide (binary_lt' ha (binary_mul' (const 4)
          (binary_add' hlinks (augmentedFreeSiteCount_polyTime r hW hn ht hpc hC))))
        (evalAugBand3_polyTime emit addr sel cmp family alu p dst hx hchkLen hinp hC hwc hlinks
          (augmentedFreeInputCount_polyTime r hW hn ht hpc) ha)
        (ite_decide (binary_lt' ha hlit) (const 0) ?_)))
  have hq := binary_add' hlit (binary_mul' (eFreeWindowParamsBin_R_polyTime hx) hn)
  refine ite_decide (binary_lt' ha hq)
    (evalAugBand5_polyTime emit addr sel cmp family alu p dst hx hchk hproc hinp hC hwc hV hChk hlit
      ha) (ite_decide ?_ ?_ (const 0))
  · have := eFreeWindowParamsBin_sz_polyTime hx
    dsimp only [counterSpan]
    fun_prop
  · exact listGetD_binary (encA := encNat) (encL := encList encNat) 0
      (eFreeWindowParamsBin_querySlice_polyTime hx)
      (binary_sub' ha (binary_max' (eFreeWindowParamsBin_first_polyTime hx) hq))

end Cslib.WordRAM.Probe.NativeTraceCheck
