/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagBroadcast
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagClockBuilders

/-!
# Circuit-DAG builders for the event circuitry of a clock

The augmented public circuit runs a clock over the `t` ticks of a register trace, and
`EventOutput.circuitry` is its whole per-clock part: the action computation
`PublicBuses.actionClock`, which fetches and executes one instruction per tick, followed by the
comparison and event rows of every tick. This module gives `DagState` builders that append a
constant number of nodes for each of these circuits, plus `68 * d` nodes for the instruction
lookup, where `d` is the sorting depth of the batch lookup. They assemble the clock row builders
of `CircuitDagClockBuilders` and the compact lookup of `CircuitDagBroadcast`.

The builders read their leaf circuits and the program table from a `ClockLeaves`, so they compute
from data alone. Each `_spec` theorem says that, from a valid state, the builder returns a state
that extends it, is still valid, has a node realizing the target circuit, and has exactly the
stated number of new nodes. The specs of the fetch and action builders assume the equation of
every leaf code they read and, for the program table, `ClockLeaves.HoldsProgram`. The event
circuitry reads every field, so its spec is stated for `ClockLeaves.ofFamilies`.

## Main definitions

* `DagState.buildFetchRaw`, `DagState.buildFetchRowsRaw`: the instruction fetch, without and with
  the address bank.
* `DagState.buildActionClockRaw`: the action computation of a clock.
* `DagState.buildEventCircuitryRaw`: the event circuitry of a clock.

## Main results

From a valid state, the builders append nodes realizing the following circuits, where `d` is the
sorting depth of the batch lookup:

* `DagState.buildFetchRowsRaw_spec`: `PublicWiring.fetchRows` in `37 + 68 * d` nodes, given the
  address leaf code and `ClockLeaves.HoldsProgram`.
* `DagState.buildActionClockRaw_spec`: `PublicBuses.actionClock` in `69 + 68 * d` nodes, given the
  address, control and arithmetic leaf codes and `ClockLeaves.HoldsProgram`.
* `DagState.buildEventCircuitryRaw_spec`: `EventOutput.circuitry` in `102 + 68 * d` nodes, from
  `ClockLeaves.ofFamilies`.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.DagState

open WordRAM.RegisterTrace WordRAM.RegisterTrace.Compiler
open Jobs PublicWiring OutputBuses PublicClock

/-! ### The instruction fetch -/

/-- Append `fetch w ticks p`, reading the program table from `L`: the compact lookup and one
instruction decoder per tick. -/
def buildFetchRaw (s : DagState WireExpr SubstExpr AugFamily) (w ticks : ℕ) (L : ClockLeaves) :
    DagState WireExpr SubstExpr AugFamily × ℕ :=
  let k := pcBits L.progLen
  let v := 5 + (w + (w + w))
  let (s, cl) := s.buildCompactLookup w ticks L.progLen L.opcodes L.argsA L.argsB L.argsC
  let (s, dec) := s.buildInstructionDecoder w
  let (s, rep) := s.push (.replicate v ticks dec)
  s.push (.comp (ticks * k) rep cl)

/-- From a valid state, `buildFetchRaw` appends `fetch w ticks p`, which looks up and decodes the
instruction of every tick, in `34 + 68 * d` nodes, where `d` is the sorting depth of the batch
lookup, given that `L` holds the program table of `p`. -/
theorem buildFetchRaw_spec {s : DagState WireExpr SubstExpr AugFamily} (hV : s.Valid)
    (w ticks : ℕ) (L : ClockLeaves) {r : ℕ} {p : List (Instruction .exact r)}
    (hp : L.HoldsProgram p) :
    let res := s.buildFetchRaw w ticks L
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (fetch w ticks p) ∧
      res.1.nodes.length = s.nodes.length + 34 +
        68 * batchLookupCircuit.depth ticks (pcBits p.length) := by
  obtain ⟨hlen, hop, hA, hB, hC⟩ := hp
  dsimp only [buildFetchRaw]
  rw [hlen, hop, hA, hB, hC]
  obtain ⟨e1, v1, hcl, hlen1⟩ := buildCompactLookup_spec hV w ticks p
  obtain ⟨e2, v2, hdec, hlen2⟩ := buildInstructionDecoder_spec v1 w
  dag_push e3 v3 hrep := push_replicate v2 ticks hdec
  dag_push e4 v4 hres := push_comp v3 ((chain_ext [e2, e3]).has hcl) hrep
  refine ⟨chain_ext [e1, e2, e3, e4], v4, hres, ?_⟩
  simp only [push_length] at hlen2 ⊢
  omega

/-- Append `PublicWiring.fetchRows addr w k ticks p`, reading the address leaf and the program
table from `L`: one address circuit per tick, followed by the instruction fetch. -/
def buildFetchRowsRaw (s : DagState WireExpr SubstExpr AugFamily) (w k ticks : ℕ)
    (L : ClockLeaves) : DagState WireExpr SubstExpr AugFamily × ℕ :=
  let (s, ad) := s.push (.leaf (2 * k) L.addrCode)
  let (s, rep) := s.push (.replicate (2 * k) ticks ad)
  let (s, ft) := s.buildFetchRaw w ticks L
  s.push (.comp (ticks * (2 * k)) ft rep)

/-- From a valid state, `buildFetchRowsRaw` appends `PublicWiring.fetchRows`, which computes the
program counter of every tick and fetches its instruction, in `37 + 68 * d` nodes, where `d` is the
sorting depth of the batch lookup, given the code of the address leaf and given that `L` holds the
program table of `p`. -/
theorem buildFetchRowsRaw_spec {s : DagState WireExpr SubstExpr AugFamily} (hV : s.Valid)
    (w k ticks : ℕ) (L : ClockLeaves) {addr : AddressFamily} {r : ℕ}
    {p : List (Instruction .exact r)} (haddr : L.addrCode = (addr.circuitry (p.length, k)).code)
    (hp : L.HoldsProgram p) :
    let res := s.buildFetchRowsRaw w k ticks L
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (fetchRows addr w k ticks p) ∧
      res.1.nodes.length = s.nodes.length + 37 +
        68 * batchLookupCircuit.depth ticks (pcBits p.length) := by
  dsimp only [buildFetchRowsRaw]
  rw [haddr]
  dag_push e1 v1 had := push_leaf hV (addr.circuitry (p.length, k))
  dag_push e2 v2 hrep := push_replicate v1 ticks had
  obtain ⟨e3, v3, hft, hlen3⟩ := buildFetchRaw_spec v2 w ticks L hp
  dag_push e4 v4 hres := push_comp v3 (e3.has hrep) hft
  refine ⟨chain_ext [e1, e2, e3, e4], v4, hres, ?_⟩
  simp only [push_length] at hlen3 ⊢
  omega

/-! ### The action computation and the event circuitry -/

/-- Append `PublicBuses.actionClock addr family alu w k t h p`, reading the address, control and
arithmetic leaves and the program table from `L`: the row shift, the row preparation, the
instruction fetch and the checked arithmetic of every tick. -/
def buildActionClockRaw (s : DagState WireExpr SubstExpr AugFamily) (r w k t : ℕ)
    (L : ClockLeaves) : DagState WireExpr SubstExpr AugFamily × ℕ :=
  let rowW := (r + 2) * k
  let inp := (rowW + t * rowW) + t * (w + 1)
  let midIn := t * rowW + t * (w + 1)
  let (s, sh) := s.buildShiftRows rowW (w + 1) t
  let (s, pr) := s.buildPrepare r w k t
  let (s, fr) := s.buildFetchRowsRaw w k t L
  let (s, jt) := s.buildJointRaw r w L
  let (s, fa) := s.buildAfterFetch (2 * k) (aluWidth w) (r * w + (w + 1)) t fr jt
  let (s, fromR) := s.push (.comp midIn fa pr)
  s.push (.comp inp fromR sh)

/-- From a valid state, `buildActionClockRaw` appends `PublicBuses.actionClock`, the action
computation of every tick of the clock, in `69 + 68 * d` nodes, where `d` is the sorting depth of
the batch lookup, given the codes of the address, control and arithmetic leaves and given that `L`
holds the program table of `p`. -/
theorem buildActionClockRaw_spec {s : DagState WireExpr SubstExpr AugFamily} (hV : s.Valid)
    (r w k t : ℕ) (h : w ≤ k) (L : ClockLeaves) {addr : AddressFamily}
    {family : PublicControl.Family} {alu : ExactArithmetic.Family}
    {p : List (Instruction .exact r)} (haddr : L.addrCode = (addr.circuitry (p.length, k)).code)
    (hfam : L.familyCode = (family.circuitry r w).code)
    (halu : L.aluCode = (alu.circuitry r w).code) (hp : L.HoldsProgram p) :
    let res := s.buildActionClockRaw r w k t L
    s.Extends res.1 ∧ res.1.Valid ∧
      res.1.Has res.2 (PublicBuses.actionClock addr family alu w k t h p) ∧
      res.1.nodes.length = s.nodes.length + 69 +
        68 * batchLookupCircuit.depth t (pcBits p.length) := by
  dsimp only [buildActionClockRaw]
  obtain ⟨e1, v1, hsh, hlen1⟩ := buildShiftRows_spec hV ((r + 2) * k) (w + 1) t
  obtain ⟨e2, v2, hpr, hlen2⟩ := buildPrepare_spec v1 r w k t h
  obtain ⟨e3, v3, hfr, hlen3⟩ := buildFetchRowsRaw_spec v2 w k t L haddr hp
  obtain ⟨e4, v4, hjt, hlen4⟩ := buildJointRaw_spec v3 r w L hfam halu
  obtain ⟨e5, v5, hfa, hlen5⟩ := buildAfterFetch_spec v4 (e4.has hfr) hjt
  dag_push e6 v6 hfromR := push_comp v5 ((chain_ext [e3, e4, e5]).has hpr) hfa
  dag_push e7 v7 hres := push_comp v6 ((chain_ext [e2, e3, e4, e5, e6]).has hsh) hfromR
  refine ⟨chain_ext [e1, e2, e3, e4, e5, e6, e7], v7, hres, ?_⟩
  rw [push_length, push_length]
  omega

/-- Append `EventOutput.circuitry emit addr sel cmp family alu w k t h p`, reading every leaf and
the program table from `L`: the action computation joined with the row inputs of every tick,
followed by one comparison bank and one event row per tick. -/
def buildEventCircuitryRaw (s : DagState WireExpr SubstExpr AugFamily) (r w k t : ℕ)
    (L : ClockLeaves) : DagState WireExpr SubstExpr AugFamily × ℕ :=
  let D := rowWidth r k
  let inp := clockWidth D (w + 1) t
  let auxW := D + (D + (w + 1))
  let rowIn := actionWidth r w + auxW
  let (s, act) := s.buildActionClockRaw r w k t L
  let (s, aux) := s.buildRowAux D (w + 1) t
  let (s, joined) := s.buildJoin inp t (actionWidth r w) auxW act aux
  let (s, cbank) := s.buildComparisonBankRaw r w k L
  let (s, bankRep) := s.push (.replicate rowIn t cbank)
  let (s, em) := s.buildEmitRowRaw r w k L
  let (s, emRep) := s.push (.replicate rowIn t em)
  let (s, both) := s.push (.append (t * rowIn) bankRep emRep)
  s.push (.comp inp both joined)

/-- From a valid state, `buildEventCircuitryRaw` appends `EventOutput.circuitry`, the event
circuitry of a clock with the given uniform families and program `p`, in `102 + 68 * d` nodes,
where `d` is the sorting depth of the batch lookup. It reads every field of the `ClockLeaves`, so
the statement is for `ClockLeaves.ofFamilies`. -/
theorem buildEventCircuitryRaw_spec {s : DagState WireExpr SubstExpr AugFamily} (hV : s.Valid)
    (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w k t : ℕ) (h : w ≤ k) (p : List (Instruction .exact r)) :
    let res := s.buildEventCircuitryRaw r w k t
      (ClockLeaves.ofFamilies emit addr sel cmp family alu w k p)
    s.Extends res.1 ∧ res.1.Valid ∧
      res.1.Has res.2 (EventOutput.circuitry emit addr sel cmp family alu w k t h p) ∧
      res.1.nodes.length = s.nodes.length + 102 +
        68 * batchLookupCircuit.depth t (pcBits p.length) := by
  set L := ClockLeaves.ofFamilies emit addr sel cmp family alu w k p
  dsimp only [buildEventCircuitryRaw]
  obtain ⟨e1, v1, hact, hlen1⟩ :=
    buildActionClockRaw_spec hV r w k t h L rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨e2, v2, haux, hlen2⟩ := buildRowAux_spec v1 (rowWidth r k) (w + 1) t
  obtain ⟨e3, v3, hjoined, hlen3⟩ := buildJoin_spec v2 (e2.has hact) haux
  obtain ⟨e4, v4, hbank, hlen4⟩ :=
    buildComparisonBankRaw_spec v3 r w k L rfl rfl rfl
  dag_push e5 v5 hbankRep := push_replicate v4 t hbank
  obtain ⟨e6, v6, hem, hlen6⟩ := buildEmitRowRaw_spec v5 r w k L rfl
  dag_push e7 v7 hemRep := push_replicate v6 t hem
  dag_push e8 v8 hboth := push_append v7 ((chain_ext [e6, e7]).has hbankRep) hemRep
  dag_push e9 v9 hres := push_comp v8 ((chain_ext [e4, e5, e6, e7, e8]).has hjoined) hboth
  refine ⟨chain_ext [e1, e2, e3, e4, e5, e6, e7, e8, e9], v9, hres, ?_⟩
  simp only [push_length, clockWidth, rowWidth, actionWidth, packetWidth, auxWidth] at *
  omega

end Cslib.Circuits.Boolean.DagState
