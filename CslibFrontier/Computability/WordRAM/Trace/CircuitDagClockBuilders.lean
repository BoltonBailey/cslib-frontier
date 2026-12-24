/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagBuilder
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagWireClock
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagWireFetch

/-!
# Circuit-DAG builders for the clock rows

The augmented public circuit runs a clock: one row of per-tick circuitry for each of the `t`
ticks of a register trace. The row circuits are replicated, so a circuit DAG can store each of
them once and wire the copies with a constant number of nodes, independent of `t`. This module
gives `DagState` builders that append those nodes for the clock row circuits.

Each `_spec` theorem says that, from a valid state, the builder returns a state that extends it,
is still valid, has a node realizing the target circuit, and has exactly the stated number of
new nodes. The circuits generated from uniform families enter as leaves. Their codes are read
from a `ClockLeaves` table of raw gate codes, so the builders compute from data alone, and the
specs take the code of each leaf they read as a hypothesis.

## Main definitions

* `ClockLeaves`: the raw codes of the leaf circuits of one clock and the program table.
* `ClockLeaves.ofFamilies`: the table of a clock with given uniform families and program, and
  `ClockLeaves.HoldsProgram`: the table holds the program table of a given program.
* `DagState.buildShiftRows`, `DagState.buildPrepare`, `DagState.buildInstructionDecoder`,
  `DagState.buildJointRaw`, `DagState.buildAfterFetch`: the action frontend of a clock row.
* `DagState.buildJoin`, `DagState.buildRowAux`, `DagState.buildComparisonBankRaw`,
  `DagState.buildEmitRowRaw`: the row inputs, comparisons and event output of a clock row.

## Main results

From a valid state, the builders append nodes realizing:

* `DagState.buildPrepare_spec`: `PublicBuses.prepare r w k t h` (where `h : w ≤ k`) in 12 nodes.
* `DagState.buildAfterFetch_spec`: `Circuit.mapBatch t Crom Cc` in 8 nodes, given nodes realizing
  `Crom` and `Cc`.
* `DagState.buildRowAux_spec`: `PublicClock.rowAux` in 17 nodes.
* `DagState.buildComparisonBankRaw_spec`: `OutputBuses.comparisonBank` in 6 nodes, given the codes
  of its input-wiring, selector and comparator leaves.
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler

/-- The raw gate codes of the leaf circuits of one clock, and the program table read by its
instruction fetch. The builders read their leaves from this table, so they compute from data
alone.

The clock has `r` registers of `w` bits, rows of bus width `k` and program `p`. Each field is meant
to hold the value its docstring names, and `ClockLeaves.ofFamilies` fills every field so. The
structure does not enforce this: each `_spec` either assumes what it needs about the fields it
reads, an equation for each leaf code and `ClockLeaves.HoldsProgram` for the program table, or is
stated for `ClockLeaves.ofFamilies`. `DagState.buildJointRaw` reads `familyCode` and `aluCode`,
`DagState.buildComparisonBankRaw` reads `allInputsCode`, `selCode` and `cmpCode`,
`DagState.buildEmitRowRaw` reads `emitCode`, `DagState.buildFetchRowsRaw` reads `addrCode`, and
`DagState.buildFetchRaw` reads the program table `progLen`, `opcodes`, `argsA`, `argsB` and
`argsC`. -/
structure ClockLeaves where
  /-- Meant to hold the code of `addr.circuitry (p.length, k)` for the address family `addr`. -/
  addrCode : List (Circuits.Boolean.Op × List ℕ) × List ℕ
  /-- Meant to hold the code of `family.circuitry r w` for the control family `family`. -/
  familyCode : List (Circuits.Boolean.Op × List ℕ) × List ℕ
  /-- Meant to hold the code of `alu.circuitry r w` for the arithmetic family `alu`. -/
  aluCode : List (Circuits.Boolean.Op × List ℕ) × List ℕ
  /-- Meant to hold the code of `OutputBuses.allInputs r w k`. -/
  allInputsCode : List (Circuits.Boolean.Op × List ℕ) × List ℕ
  /-- Meant to hold the code of `sel.circuitry (0, k)` for the selector family `sel`. -/
  selCode : List (Circuits.Boolean.Op × List ℕ) × List ℕ
  /-- Meant to hold the code of `cmp.circuitry r k` for the row-adjacency family `cmp`. -/
  cmpCode : List (Circuits.Boolean.Op × List ℕ) × List ℕ
  /-- Meant to hold the code of `emit.circuitry w k` for the event family `emit`. -/
  emitCode : List (Circuits.Boolean.Op × List ℕ) × List ℕ
  /-- Meant to hold the instruction count `p.length`. -/
  progLen : ℕ
  /-- Meant to hold the `2 ^ pcBits progLen` opcodes of `p`, padded. -/
  opcodes : List ℕ
  /-- Meant to hold the `2 ^ pcBits progLen` first operands of `p`, padded. -/
  argsA : List ℕ
  /-- Meant to hold the `2 ^ pcBits progLen` second operands of `p`, padded. -/
  argsB : List ℕ
  /-- Meant to hold the `2 ^ pcBits progLen` third operands of `p`, padded. -/
  argsC : List ℕ

/-- The `ClockLeaves` of a clock with event family `emit`, address family `addr`, selector family
`sel`, row-adjacency family `cmp`, control family `family`, arithmetic family `alu`, words of `w`
bits, rows of bus width `k` and program `p`: every field holds the value its docstring names. -/
def ClockLeaves.ofFamilies (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
    (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w k : ℕ) (p : List (Jobs.Instruction .exact r)) :
    ClockLeaves where
  addrCode := (addr.circuitry (p.length, k)).code
  familyCode := (family.circuitry r w).code
  aluCode := (alu.circuitry r w).code
  allInputsCode := (OutputBuses.allInputs r w k).code
  selCode := (sel.circuitry (0, k)).code
  cmpCode := (cmp.circuitry r k).code
  emitCode := (emit.circuitry w k).code
  progLen := p.length
  opcodes := DagWires.programColumn p (·.opcode)
  argsA := DagWires.programColumn p (·.first)
  argsB := DagWires.programColumn p (·.second)
  argsC := DagWires.programColumn p (·.third)

/-- `L` holds the program table of `p`: its instruction count, and the columns
`DagWires.programColumn p` of the opcodes and of the first, second and third operands of `p`. -/
structure ClockLeaves.HoldsProgram (L : ClockLeaves) {r : ℕ}
    (p : List (Jobs.Instruction .exact r)) : Prop where
  /-- `progLen` is the instruction count of `p`. -/
  progLen_eq : L.progLen = p.length
  /-- `opcodes` lists the opcodes of `p`. -/
  opcodes_eq : L.opcodes = DagWires.programColumn p (·.opcode)
  /-- `argsA` lists the first operands of `p`. -/
  argsA_eq : L.argsA = DagWires.programColumn p (·.first)
  /-- `argsB` lists the second operands of `p`. -/
  argsB_eq : L.argsB = DagWires.programColumn p (·.second)
  /-- `argsC` lists the third operands of `p`. -/
  argsC_eq : L.argsC = DagWires.programColumn p (·.third)

end Cslib.WordRAM.RegisterTrace.Compiler

namespace Cslib.Circuits.Boolean.DagState

open WireExpr (idE shiftE)
open WordRAM.RegisterTrace.Compiler
open PublicWiring OutputBuses PublicClock

variable {S F : Type*}

private theorem push_wire_rowPins [DagSubstMap S] [DagCodeFamily F]
    {s : DagState WireExpr S F} (hV : s.Valid) (a b t : ℕ) :
    let res := s.push (.wire (t * a + t * b) (t * (a + b)) (DagWires.rowPinsExpr a b t))
    s.Extends res.1 ∧ res.1.Valid ∧
      res.1.Has res.2 (Circuit.wiring signature (Circuit.rowPins a b t)) :=
  push_with_extension <| push_wire_of_realizes hV (DagWires.rowPinsExpr a b t) _
    (Dag.realizes_rowPins (push_getElem?_self _ _))

/-! ### The action frontend -/

/-- Append `PublicBuses.shiftRows rowW slotW t` in 5 nodes. -/
def buildShiftRows (s : DagState WireExpr S F) (rowW slotW t : ℕ) : DagState WireExpr S F × ℕ :=
  let front := rowW + t * rowW
  let inp := front + t * slotW
  let (s, pre) := s.push (.wire front (t * rowW) idE)
  let (s, ca) := s.push (.wire inp front idE)
  let (s, left) := s.push (.comp inp pre ca)
  let (s, right) := s.push (.wire inp (t * slotW) (shiftE front))
  s.push (.append inp left right)

/-- From a valid state, `buildShiftRows` appends `PublicBuses.shiftRows`, which shifts the stored
rows by one tick and keeps the public slots, in 5 nodes. -/
theorem buildShiftRows_spec [DagSubstMap S] [DagCodeFamily F] {s : DagState WireExpr S F}
    (hV : s.Valid) (rowW slotW t : ℕ) :
    let res := s.buildShiftRows rowW slotW t
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (PublicBuses.shiftRows rowW slotW t) ∧
      res.1.nodes.length = s.nodes.length + 5 := by
  dsimp only [buildShiftRows]
  obtain ⟨e1, v1, hpre⟩ := push_with_extension <|
    push_wire_of_realizes hV idE _ (Dag.realizes_prefixPins (push_getElem?_self s _))
  obtain ⟨e2, v2, hres⟩ := push_comp_castAdd_append_natAdd v1 (n := t * slotW) hpre
  exact ⟨e1.trans e2, v2, hres, by simp only [push_length]⟩

/-- Append `PublicBuses.prepare r w k t h` in 12 nodes. -/
def buildPrepare (s : DagState WireExpr S F) (r w k t : ℕ) : DagState WireExpr S F × ℕ :=
  let rowW := (r + 2) * k
  let inp := t * rowW + t * (w + 1)
  let (s, rows) := s.push (.wire inp (t * rowW) idE)
  let (s, slots) := s.push (.wire inp (t * (w + 1)) (shiftE (t * rowW)))
  let (s, hp) := s.push (.wire rowW (2 * k) idE)
  let (s, hpRep) := s.push (.replicate rowW t hp)
  let (s, hs) := s.push (.comp inp hpRep rows)
  let (s, rp) := s.push (.wire rowW (r * w) (DagWires.regPinsExpr w k))
  let (s, rpRep) := s.push (.replicate rowW t rp)
  let (s, rs) := s.push (.comp inp rpRep rows)
  let (s, rsSlots) := s.push (.append inp rs slots)
  let (s, rpins) := s.push (.wire (t * (r * w) + t * (w + 1)) (t * (r * w + (w + 1)))
    (DagWires.rowPinsExpr (r * w) (w + 1) t))
  let (s, right) := s.push (.comp inp rpins rsSlots)
  s.push (.append inp hs right)

/-- From a valid state, `buildPrepare` appends `PublicBuses.prepare`, which projects the headers
and the register words of every row, in 12 nodes. -/
theorem buildPrepare_spec [DagSubstMap S] [DagCodeFamily F] {s : DagState WireExpr S F}
    (hV : s.Valid) (r w k t : ℕ) (h : w ≤ k) :
    let res := s.buildPrepare r w k t
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (PublicBuses.prepare r w k t h) ∧
      res.1.nodes.length = s.nodes.length + 12 := by
  dsimp only [buildPrepare]
  set rowW := (r + 2) * k
  obtain ⟨e1, v1, hrows⟩ := push_with_extension (push_wire_castAdd hV (t * rowW) (t * (w + 1)))
  obtain ⟨e2, v2, hslots⟩ := push_with_extension (push_wire_natAdd v1 (t * rowW) (t * (w + 1)))
  obtain ⟨e3, v3, hhp⟩ := push_with_extension <|
    push_wire_of_realizes v2 idE _ (Dag.realizes_headerPins (push_getElem?_self _ _))
  obtain ⟨e4, v4, hhpRep⟩ := push_with_extension (push_replicate v3 t hhp)
  obtain ⟨e5, v5, hhs⟩ := push_with_extension <|
    push_comp v4 ((e2.trans <| e3.trans e4).has hrows) hhpRep
  obtain ⟨e6, v6, hrp⟩ := push_with_extension <| push_wire_of_realizes v5
    (DagWires.regPinsExpr w k) _ (Dag.realizes_regPins h (push_getElem?_self _ _))
  obtain ⟨e7, v7, hrpRep⟩ := push_with_extension (push_replicate v6 t hrp)
  have e27 := e2.trans <| e3.trans <| e4.trans <| e5.trans <| e6.trans e7
  obtain ⟨e8, v8, hrs⟩ := push_with_extension (push_comp v7 (e27.has hrows) hrpRep)
  obtain ⟨e9, v9, hrsSlots⟩ := push_with_extension <|
    push_append v8 hrs ((e3.trans <| e4.trans <| e5.trans <| e6.trans <| e7.trans e8).has hslots)
  obtain ⟨e10, v10, hrpins⟩ := push_wire_rowPins v9 (r * w) (w + 1) t
  obtain ⟨e11, v11, hright⟩ := push_with_extension (push_comp v10 (e10.has hrsSlots) hrpins)
  have e611 := e6.trans <| e7.trans <| e8.trans <| e9.trans <| e10.trans e11
  obtain ⟨e12, v12, hres⟩ := push_with_extension (push_append v11 (e611.has hhs) hright)
  refine ⟨e1.trans <| e2.trans <| e3.trans <| e4.trans <| e5.trans <| e611.trans e12, v12, hres,
    ?_⟩
  simp only [push_length]

/-- Append `instructionDecoder w` in 5 nodes. -/
def buildInstructionDecoder (s : DagState WireExpr S F) (w : ℕ) : DagState WireExpr S F × ℕ :=
  let argsW := w + (w + w)
  let inp := 5 + argsW
  let (s, mt) := s.push (.leaf 5 (mintermCircuit 5).code)
  let (s, ca) := s.push (.wire inp 5 idE)
  let (s, left) := s.push (.comp inp mt ca)
  let (s, right) := s.push (.wire inp argsW (shiftE 5))
  s.push (.append inp left right)

/-- From a valid state, `buildInstructionDecoder` appends `instructionDecoder`, which decodes the
opcode and forwards the operands, in 5 nodes. -/
theorem buildInstructionDecoder_spec [DagSubstMap S] [DagCodeFamily F]
    {s : DagState WireExpr S F} (hV : s.Valid) (w : ℕ) :
    let res := s.buildInstructionDecoder w
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (instructionDecoder w) ∧
      res.1.nodes.length = s.nodes.length + 5 := by
  dsimp only [buildInstructionDecoder]
  obtain ⟨e1, v1, hmt⟩ := push_with_extension (push_leaf hV (mintermCircuit 5))
  obtain ⟨e2, v2, hres⟩ := push_comp_castAdd_append_natAdd v1 (n := w + (w + w)) hmt
  exact ⟨e1.trans e2, v2, hres, by simp only [push_length]⟩

/-- Append `PublicControl.joint family alu r w` in 5 nodes, reading the family and arithmetic
leaves from `L`. -/
def buildJointRaw (s : DagState WireExpr S F) (r w : ℕ) (L : ClockLeaves) :
    DagState WireExpr S F × ℕ :=
  let inp := aluWidth w + (r * w + (w + 1))
  let aluIn := aluWidth w + r * w
  let (s, fam) := s.push (.leaf inp L.familyCode)
  let (s, aluN) := s.push (.leaf aluIn L.aluCode)
  let (s, pins) := s.push (.wire inp aluIn idE)
  let (s, right) := s.push (.comp inp aluN pins)
  s.push (.append inp fam right)

/-- From a valid state, `buildJointRaw` appends `PublicControl.joint`, the control packet next to
the checked arithmetic, in 5 nodes, given the codes of the two leaves it reads. -/
theorem buildJointRaw_spec [DagSubstMap S] [DagCodeFamily F] {s : DagState WireExpr S F}
    (hV : s.Valid) (r w : ℕ) (L : ClockLeaves) {family : PublicControl.Family}
    {alu : ExactArithmetic.Family} (hfam : L.familyCode = (family.circuitry r w).code)
    (halu : L.aluCode = (alu.circuitry r w).code) :
    let res := s.buildJointRaw r w L
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (PublicControl.joint family alu r w) ∧
      res.1.nodes.length = s.nodes.length + 5 := by
  dsimp only [buildJointRaw]
  rw [hfam, halu]
  obtain ⟨e1, v1, hfamN⟩ := push_with_extension (push_leaf hV (family.circuitry r w))
  obtain ⟨e2, v2, haluN⟩ := push_with_extension (push_leaf v1 (alu.circuitry r w))
  obtain ⟨e3, v3, hpins⟩ := push_with_extension <| push_wire v2 idE (PublicControl.aluPins r w)
    fun i => by refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;> simp [PublicControl.aluPins]
  obtain ⟨e4, v4, hright⟩ := push_with_extension (push_comp v3 hpins (e3.has haluN))
  obtain ⟨e5, v5, hres⟩ := push_with_extension <|
    push_append v4 ((e2.trans <| e3.trans e4).has hfamN) hright
  exact ⟨e1.trans <| e2.trans <| e3.trans <| e4.trans e5, v5, hres, by simp only [push_length]⟩

/-- Append `Circuit.mapBatch t rom c` in 8 nodes, given nodes `rom` and `c` for its circuits. -/
def buildAfterFetch (s : DagState WireExpr S F) (a q n t rom c : ℕ) :
    DagState WireExpr S F × ℕ :=
  let inp := t * a + t * n
  let (s, ca) := s.push (.wire inp (t * a) idE)
  let (s, left) := s.push (.comp inp rom ca)
  let (s, right) := s.push (.wire inp (t * n) (shiftE (t * a)))
  let (s, app) := s.push (.append inp left right)
  let (s, rp) := s.push (.wire (t * q + t * n) (t * (q + n)) (DagWires.rowPinsExpr q n t))
  let (s, mid) := s.push (.comp inp rp app)
  let (s, rep) := s.push (.replicate (q + n) t c)
  s.push (.comp inp rep mid)

/-- From a valid state with nodes `rom` and `c` realizing `Crom` and `Cc`, `buildAfterFetch`
appends the batch map `Circuit.mapBatch t Crom Cc`, which feeds each output block of `Crom` with
its auxiliary wires into a copy of `Cc`, in 8 nodes. -/
theorem buildAfterFetch_spec [DagSubstMap S] [DagCodeFamily F] {s : DagState WireExpr S F}
    (hV : s.Valid) {a q n m t rom c : ℕ}
    {Crom : Circuit signature (t * a) (t * q)} {Cc : Circuit signature (q + n) m}
    (hrom : s.Has rom Crom) (hc : s.Has c Cc) :
    let res := s.buildAfterFetch a q n t rom c
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (Circuit.mapBatch t Crom Cc) ∧
      res.1.nodes.length = s.nodes.length + 8 := by
  dsimp only [buildAfterFetch]
  obtain ⟨e1, v1, happ⟩ := push_comp_castAdd_append_natAdd hV (n := t * n) hrom
  obtain ⟨e2, v2, hrp⟩ := push_wire_rowPins v1 q n t
  obtain ⟨e3, v3, hmid⟩ := push_with_extension (push_comp v2 (e2.has happ) hrp)
  obtain ⟨e4, v4, hrep⟩ := push_with_extension <|
    push_replicate v3 t ((e1.trans <| e2.trans e3).has hc)
  obtain ⟨e5, v5, hres⟩ := push_with_extension (push_comp v4 (e4.has hmid) hrep)
  exact ⟨e1.trans <| e2.trans <| e3.trans <| e4.trans e5, v5, hres, by simp only [push_length]⟩

/-! ### Row inputs, comparisons and event output -/

/-- Append `PublicClock.join l r` in 3 nodes, given nodes `l` and `r` for its two streams. -/
def buildJoin (s : DagState WireExpr S F) (n t a b l r : ℕ) : DagState WireExpr S F × ℕ :=
  let (s, app) := s.push (.append n l r)
  let (s, rp) := s.push (.wire (t * a + t * b) (t * (a + b)) (DagWires.rowPinsExpr a b t))
  s.push (.comp n rp app)

/-- From a valid state with nodes `l` and `r` realizing `Cl` and `Cr`, `buildJoin` appends
`PublicClock.join Cl Cr`, which interleaves the two block streams tick by tick, in 3 nodes. -/
theorem buildJoin_spec [DagSubstMap S] [DagCodeFamily F] {s : DagState WireExpr S F}
    (hV : s.Valid) {n t a b l r : ℕ}
    {Cl : Circuit signature n (t * a)} {Cr : Circuit signature n (t * b)}
    (hl : s.Has l Cl) (hr : s.Has r Cr) :
    let res := s.buildJoin n t a b l r
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (PublicClock.join Cl Cr) ∧
      res.1.nodes.length = s.nodes.length + 3 := by
  dsimp only [buildJoin]
  obtain ⟨e1, v1, happ⟩ := push_with_extension (push_append hV hl hr)
  obtain ⟨e2, v2, hrp⟩ := push_wire_rowPins v1 a b t
  obtain ⟨e3, v3, hres⟩ := push_with_extension (push_comp v2 (e2.has happ) hrp)
  exact ⟨e1.trans <| e2.trans e3, v3, hres, by simp only [push_length]⟩

/-- Append `PublicClock.rowAux rowW slotW t` in 17 nodes. -/
def buildRowAux (s : DagState WireExpr S F) (rowW slotW t : ℕ) : DagState WireExpr S F × ℕ :=
  let inp := clockWidth rowW slotW t
  let (s, sh) := s.buildShiftRows rowW slotW t
  let (s, ca1) := s.push (.wire (t * rowW + t * slotW) (t * rowW) idE)
  let (s, prior) := s.push (.comp inp ca1 sh)
  let (s, na1) := s.push (.wire (rowW + t * rowW) (t * rowW) (shiftE rowW))
  let (s, ca2) := s.push (.wire inp (rowW + t * rowW) idE)
  let (s, next) := s.push (.comp inp na1 ca2)
  let (s, slots) := s.push (.wire inp (t * slotW) (shiftE (rowW + t * rowW)))
  let (s, ns) := s.buildJoin inp t rowW slotW next slots
  s.buildJoin inp t rowW (rowW + slotW) prior ns

/-- From a valid state, `buildRowAux` appends `PublicClock.rowAux`, which separates the prior
row, the next row and the public slot of every tick, in 17 nodes. -/
theorem buildRowAux_spec [DagSubstMap S] [DagCodeFamily F] {s : DagState WireExpr S F}
    (hV : s.Valid) (rowW slotW t : ℕ) :
    let res := s.buildRowAux rowW slotW t
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (PublicClock.rowAux rowW slotW t) ∧
      res.1.nodes.length = s.nodes.length + 17 := by
  dsimp only [buildRowAux]
  obtain ⟨e1, v1, hsh, hlen1⟩ := buildShiftRows_spec hV rowW slotW t
  obtain ⟨e2, v2, hca1⟩ := push_with_extension (push_wire_castAdd v1 (t * rowW) (t * slotW))
  obtain ⟨e3, v3, hprior⟩ := push_with_extension (push_comp v2 (e2.has hsh) hca1)
  obtain ⟨e4, v4, hna1⟩ := push_with_extension (push_wire_natAdd v3 rowW (t * rowW))
  obtain ⟨e5, v5, hca2⟩ := push_with_extension (push_wire_castAdd v4 (rowW + t * rowW) (t * slotW))
  obtain ⟨e6, v6, hnext⟩ := push_with_extension (push_comp v5 hca2 (e5.has hna1))
  obtain ⟨e7, v7, hslots⟩ := push_with_extension (push_wire_natAdd v6 (rowW + t * rowW) (t * slotW))
  obtain ⟨e8, v8, hns, hlen8⟩ := buildJoin_spec v7 (e7.has hnext) hslots
  obtain ⟨e9, v9, hres, hlen9⟩ :=
    buildJoin_spec v8 ((e4.trans <| e5.trans <| e6.trans <| e7.trans e8).has hprior) hns
  refine ⟨e1.trans <| e2.trans <| e3.trans <| e4.trans <| e5.trans <| e6.trans <| e7.trans <|
    e8.trans e9, v9, hres, ?_⟩
  rw [hlen9, hlen8]
  simp only [push_length]
  omega

/-- Append `OutputBuses.comparisonBank sel cmp r w k` in 6 nodes, reading the input wiring, the
selector and the comparator leaves from `L`. -/
def buildComparisonBankRaw (s : DagState WireExpr S F) (r w k : ℕ) (L : ClockLeaves) :
    DagState WireExpr S F × ℕ :=
  let inp := actionWidth r w + (rowWidth r k + (rowWidth r k + (w + 1)))
  let (s, allN) := s.push (.leaf inp L.allInputsCode)
  let (s, selN) := s.push (.leaf (13 * k) L.selCode)
  let (s, cmpN) := s.push (.leaf (10 * k) L.cmpCode)
  let (s, compN) := s.push (.comp (13 * k) cmpN selN)
  let (s, repN) := s.push (.replicate (13 * k) (r + 2) compN)
  s.push (.comp inp repN allN)

/-- From a valid state, `buildComparisonBankRaw` appends `OutputBuses.comparisonBank`, all
terminal selectors and adjacency checks of one clock row, in 6 nodes, given the codes of its
input-wiring, selector and comparator leaves. -/
theorem buildComparisonBankRaw_spec [DagSubstMap S] [DagCodeFamily F]
    {s : DagState WireExpr S F} (hV : s.Valid) (r w k : ℕ) (L : ClockLeaves)
    {sel : SelectFamily} {cmp : RowAdjacency.Family}
    (hall : L.allInputsCode = (OutputBuses.allInputs r w k).code)
    (hsel : L.selCode = (sel.circuitry (0, k)).code) (hcmp : L.cmpCode = (cmp.circuitry r k).code) :
    let res := s.buildComparisonBankRaw r w k L
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (comparisonBank sel cmp r w k) ∧
      res.1.nodes.length = s.nodes.length + 6 := by
  dsimp only [buildComparisonBankRaw]
  rw [hall, hsel, hcmp]
  obtain ⟨e1, v1, hallN⟩ := push_with_extension (push_leaf hV (OutputBuses.allInputs r w k))
  obtain ⟨e2, v2, hselN⟩ := push_with_extension (push_leaf v1 (sel.circuitry (0, k)))
  obtain ⟨e3, v3, hcmpN⟩ := push_with_extension (push_leaf v2 (cmp.circuitry r k))
  obtain ⟨e4, v4, hcompN⟩ := push_with_extension (push_comp v3 (e3.has hselN) hcmpN)
  obtain ⟨e5, v5, hrepN⟩ := push_with_extension (push_replicate v4 (r + 2) hcompN)
  obtain ⟨e6, v6, hres⟩ := push_with_extension <|
    push_comp v5 ((e2.trans <| e3.trans <| e4.trans e5).has hallN) hrepN
  exact ⟨e1.trans <| e2.trans <| e3.trans <| e4.trans <| e5.trans e6, v6, hres,
    by simp only [push_length]⟩

/-- Append `EventOutput.emitRow emit r w k` in 3 nodes, reading the emitter leaf from `L`. -/
def buildEmitRowRaw (s : DagState WireExpr S F) (r w k : ℕ) (L : ClockLeaves) :
    DagState WireExpr S F × ℕ :=
  let inp := actionWidth r w + (rowWidth r k + (rowWidth r k + (w + 1)))
  let (s, pins) := s.push (.wire inp (k + packetWidth w) (DagWires.emitterPinsExpr r w k))
  let (s, em) := s.push (.leaf (k + packetWidth w) L.emitCode)
  s.push (.comp inp em pins)

/-- From a valid state, `buildEmitRowRaw` appends `EventOutput.emitRow`, the event output of one
comparison row, in 3 nodes, given the code of the emitter leaf. -/
theorem buildEmitRowRaw_spec [DagSubstMap S] [DagCodeFamily F] {s : DagState WireExpr S F}
    (hV : s.Valid) (r w k : ℕ) (L : ClockLeaves) {emit : EventOutput.Family}
    (hemit : L.emitCode = (emit.circuitry w k).code) :
    let res := s.buildEmitRowRaw r w k L
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (EventOutput.emitRow emit r w k) ∧
      res.1.nodes.length = s.nodes.length + 3 := by
  dsimp only [buildEmitRowRaw]
  rw [hemit]
  obtain ⟨e1, v1, hpins⟩ := push_with_extension <|
    push_wire hV (DagWires.emitterPinsExpr r w k) _ (DagWires.eval_emitterPinsExpr r w k)
  obtain ⟨e2, v2, hem⟩ := push_with_extension (push_leaf v1 (emit.circuitry w k))
  obtain ⟨e3, v3, hres⟩ := push_with_extension (push_comp v2 (e2.has hpins) hem)
  exact ⟨e1.trans <| e2.trans e3, v3, hres, by simp only [push_length]⟩

end Cslib.Circuits.Boolean.DagState
