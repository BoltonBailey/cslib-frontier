/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Broadcast.WireExpr
public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPureBuilder
public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagSearchBudget
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagAugFamily
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagWireFetch
import CslibFrontier.Computability.Circuit.Boolean.CircuitDagOutPreBound

/-!
# Circuit-DAG builders for broadcast, value routing and compact lookup

This module gives `DagState` builders for the routing circuits of the register-trace compiler,
on top of the traced sorters of `CircuitDagSortBuilder`. The broadcast reads its source and link
formulas from the `pi` families `AugFamily.broadcastSources` and `AugFamily.broadcastLinks`, and
the compact lookup starts with the substitution `DagWires.compactLookupSubstExpr`.

Each `_spec` theorem says that, from a valid state, the builder returns a state that extends it,
is still valid, has a node realizing the target circuit, and has exactly the stated number of
new nodes.

## Main definitions

* `DagState.buildBroadcast`, `DagState.buildRouteValues`: `broadcastCircuit` and
  `routeValuesCircuit` for a key on the first `k` header bits tagged by bit `k`.
* `DagState.buildCompactLookup`: the instruction lookup
  `Cslib.WordRAM.RegisterTrace.Compiler.compactLookup`, from the instruction count and the
  program-table columns.

## Main results

* `DagState.buildBroadcast_spec`: `broadcastCircuit` in 12 nodes.
* `DagState.buildRouteValues_spec`: `routeValuesCircuit` of depth `d` in `23 + 68 * d` nodes.
* `DagState.buildCompactLookup_spec`: `compactLookup` in `27 + 68 * d` nodes, where `d` is the
  sorting depth of the batch lookup.
* `Dag.buildBroadcast_outPreBound_argPrevOk`: in a DAG with its children before their parents and
  bounded wires, with a valid cache, `Dag.outPreimagesDesc` lists at most one output of the
  broadcast root for every wire, and the previous argument slot search there costs
  `4 * width + 12` steps.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.DagState

open BitonicSort (arity sortTraceSize)
open WireExpr (idE)
open WordRAM.RegisterTrace

variable {S : Type*}

/-- Append `broadcastCircuit Fin.castSucc (Fin.last k) count width`, whose source and link
formulas are the `pi` families `AugFamily.broadcastSources` and `AugFamily.broadcastLinks`. -/
def buildBroadcast (s : DagState WireExpr S Compiler.AugFamily) (count k width : ℕ) :
    DagState WireExpr S Compiler.AugFamily × ℕ :=
  let R := k + 1 + width
  let inp := count * R
  let (s, srcs) := s.push (.pi inp (width * count) (.broadcastSources count k width))
  let (s, lnks) := s.push (.pi inp count (.broadcastLinks count k width))
  let (s, app1) := s.push (.append inp srcs lnks)
  let (s, prop) := s.push (.propagate count)
  let (s, rep) := s.push (.replicate (count + count) width prop)
  let (s, scw) := s.push (.wire (width * count + count) (width * (count + count))
    (DagBroadcast.scansWireExpr count width width))
  let (s, scans) := s.push (.comp (width * count + count) rep scw)
  let (s, vals) := s.push (.comp inp scans app1)
  let (s, idn) := s.push (.wire inp inp idE)
  let (s, app2) := s.push (.append inp idn vals)
  let (s, outw) := s.push (.wire (inp + width * count) inp
    (DagBroadcast.broadcastOutputExpr count (k + 1) width))
  s.push (.comp inp outw app2)

/-- From a valid state, `buildBroadcast` appends 12 nodes and realizes the broadcast over `count`
records keyed on the first `k` header bits and tagged by bit `k`. -/
theorem buildBroadcast_spec [DagSubstMap S]
    {s : DagState WireExpr S Compiler.AugFamily} (hV : s.Valid) (count k width : ℕ) :
    let res := s.buildBroadcast count k width
    s.Extends res.1 ∧ res.1.Valid ∧
      res.1.Has res.2 (broadcastCircuit (Fin.castSucc : Fin k → Fin (k + 1)) (Fin.last k)
        count width) ∧
      res.1.nodes.length = s.nodes.length + 12 := by
  dsimp only [buildBroadcast]
  dag_push e1 v1 hsrcs := push_pi hV (.broadcastSources count k width) _
    (Compiler.AugFamily.member_broadcastSources_eq count k width)
  dag_push e2 v2 hlnks := push_pi v1 (.broadcastLinks count k width) _
    (Compiler.AugFamily.member_broadcastLinks_eq count k width)
  dag_push e3 v3 happ1 := push_append v2 (e2.has hsrcs) hlnks
  dag_push e4 v4 hprop := push_propagate v3 count
  dag_push e5 v5 hrep := push_replicate v4 width hprop
  dag_push e6 v6 hscw :=
    push_wire v5 (DagBroadcast.scansWireExpr count width width) _
      (DagBroadcast.eval_scansWireExpr count width)
  dag_push e7 v7 hscans := push_comp v6 hscw (e6.has hrep)
  dag_push e8 v8 hvals := push_comp v7 ((chain_ext [e4, e5, e6, e7]).has happ1) hscans
  dag_push e9 v9 hidn := push_id v8 (count * (k + 1 + width))
  dag_push e10 v10 happ2 := push_append v9 hidn (e9.has hvals)
  dag_push e11 v11 houtw := push_wire v10 (DagBroadcast.broadcastOutputExpr count (k + 1) width) _
    (DagBroadcast.eval_broadcastOutputExpr count (k + 1) width)
  dag_push e12 v12 hres := push_comp v11 (e11.has happ2) houtw
  exact ⟨chain_ext [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12], v12, hres,
    by simp only [push_length]⟩

/-- Append `routeValuesCircuit Fin.castSucc (Fin.last k) d width`: a traced sort, a broadcast
and the reverse sort. -/
def buildRouteValues (s : DagState WireExpr S Compiler.AugFamily) (k d width : ℕ) :
    DagState WireExpr S Compiler.AugFamily × ℕ :=
  let h := k + 1
  let n := arity d
  let tr := sortTraceSize d * 2
  let key := routeValuesCircuit.matchingSelector (Fin.castSucc : Fin k → Fin h) (Fin.last k) width
  let (s, st) := s.buildSortTrace key d
  let (s, bc) := s.buildBroadcast n k width
  let (s, aw) :=
    s.push (.wire (n * (h + width)) (n * width) (DagBroadcast.answerWiringExpr h width))
  let (s, ans) := s.push (.comp (n * (h + width)) aw bc)
  let (s, idn) := s.push (.wire tr tr idE)
  let (s, par) := s.push (.parallel tr (n * (h + width)) idn ans)
  let (s, mid) := s.push (.comp (n * (h + width)) par st)
  let (s, us) := s.buildUnsort width d
  s.push (.comp (n * (h + width)) us mid)

/-- From a valid state, `buildRouteValues` appends `23 + 68 * d` nodes and realizes the value
routing of depth `d` keyed on the first `k` header bits and tagged by bit `k`. -/
theorem buildRouteValues_spec [DagSubstMap S]
    {s : DagState WireExpr S Compiler.AugFamily} (hV : s.Valid) (k d width : ℕ) :
    let res := s.buildRouteValues k d width
    s.Extends res.1 ∧ res.1.Valid ∧
      res.1.Has res.2 (routeValuesCircuit (Fin.castSucc : Fin k → Fin (k + 1)) (Fin.last k)
        d width) ∧
      res.1.nodes.length = s.nodes.length + 23 + 68 * d := by
  dsimp only [buildRouteValues]
  set h := k + 1
  set n := arity d
  set tr := sortTraceSize d * 2
  set key := routeValuesCircuit.matchingSelector (Fin.castSucc : Fin k → Fin h) (Fin.last k) width
  obtain ⟨e1, v1, hst, hlen1⟩ := buildSortTrace_spec hV key d
  obtain ⟨e2, v2, hbc, hlen2⟩ := buildBroadcast_spec v1 n k width
  dag_push e3 v3 haw := push_wire v2 (DagBroadcast.answerWiringExpr h width) _
    (DagBroadcast.eval_answerWiringExpr n h width)
  dag_push e4 v4 hans := push_comp v3 (e3.has hbc) haw
  dag_push e5 v5 hidn := push_id v4 tr
  dag_push e6 v6 hpar := push_parallel v5 hidn (e5.has hans)
  dag_push e7 v7 hmid := push_comp v6 ((chain_ext [e2, e3, e4, e5, e6]).has hst) hpar
  obtain ⟨e8, v8, hus, hlen8⟩ := buildUnsort_spec v7 width d
  dag_push e9 v9 hres := push_comp v8 (e8.has hmid) hus
  exact ⟨chain_ext [e1, e2, e3, e4, e5, e6, e7, e8, e9], v9,
    by simpa only [routeValuesCircuit, routeValuesCircuit.answerWiring] using hres,
    by rw [push_length, hlen8]; simp only [push_length, hlen2, hlen1]; omega⟩

/-- Append the instruction lookup for `progLen` instructions whose program-table columns are
`opcodes`, `argsA`, `argsB` and `argsC`: a substitution node `DagWires.compactLookupSubstExpr`
that lays out the request rows and one source row per program-table entry, the value routing, and
a wiring that keeps the request rows. `buildCompactLookup_spec` identifies it with
`compactLookup w ticks p` when `progLen = p.length` and the columns list the opcodes and the
first, second and third operands of `p`, as `DagWires.programColumn` lists them. -/
def buildCompactLookup (s : DagState WireExpr SubstExpr Compiler.AugFamily)
    (w ticks progLen : ℕ) (opcodes argsA argsB argsC : List ℕ) :
    DagState WireExpr SubstExpr Compiler.AugFamily × ℕ :=
  let k := Compiler.pcBits progLen
  let v := 5 + (w + (w + w))
  let d := batchLookupCircuit.depth ticks k
  let (s, sub) := s.push (.subst (ticks * k) (arity d * (k + 1 + v))
    (Compiler.DagWires.compactLookupSubstExpr w ticks progLen opcodes argsA argsB argsC))
  let (s, rt) := s.buildRouteValues k d v
  let (s, inner) := s.push (.comp (ticks * k) rt sub)
  let (s, outw) := s.push (.wire (arity d * v) (ticks * v) idE)
  s.push (.comp (ticks * k) outw inner)

/-- From a valid state, `buildCompactLookup` appends `27 + 68 * d` nodes, where `d` is the sorting
depth of the batch lookup, and realizes the instruction lookup `compactLookup w ticks p` from the
instruction count of `p` and the columns `DagWires.programColumn p` of its opcodes and its first,
second and third operands. -/
theorem buildCompactLookup_spec {r : ℕ} {s : DagState WireExpr SubstExpr Compiler.AugFamily}
    (hV : s.Valid) (w ticks : ℕ) (p : List (Jobs.Instruction .exact r)) :
    let res := s.buildCompactLookup w ticks p.length (Compiler.DagWires.programColumn p (·.opcode))
      (Compiler.DagWires.programColumn p (·.first)) (Compiler.DagWires.programColumn p (·.second))
      (Compiler.DagWires.programColumn p (·.third))
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (Compiler.compactLookup w ticks p) ∧
      res.1.nodes.length = s.nodes.length + 27 +
        68 * batchLookupCircuit.depth ticks (Compiler.pcBits p.length) := by
  dsimp only [buildCompactLookup]
  set k := Compiler.pcBits p.length
  set v := 5 + (w + (w + w))
  set d := batchLookupCircuit.depth ticks k
  have hpad := batchLookupCircuit.add_padding_eq_arity ticks k
  dag_push e1 v1 hsub := push_subst hV (Compiler.DagWires.compactLookupSubstExpr w ticks p.length
      (Compiler.DagWires.programColumn p (·.opcode)) (Compiler.DagWires.programColumn p (·.first))
      (Compiler.DagWires.programColumn p (·.second))
      (Compiler.DagWires.programColumn p (·.third))) _
    (Compiler.DagWires.eval_compactLookupSubstExpr w ticks p)
  obtain ⟨e2, v2, hrt, hlen2⟩ := buildRouteValues_spec v1 k d v
  dag_push e3 v3 hinner := push_comp v2 (e2.has hsub) hrt
  dag_push e4 v4 houtw := push_wire v3 idE (fun i : Fin (ticks * v) =>
      let jb := finProdFinEquiv.symm i
      finProdFinEquiv (batchOrCircuit.requestIndex hpad jb.1, jb.2))
    fun i => by
      obtain ⟨⟨req, b⟩, rfl⟩ := finProdFinEquiv.surjective i
      simp [batchOrCircuit.requestIndex, finProdFinEquiv_apply_val]
  dag_push e5 v5 hres := push_comp v4 (e4.has hinner) houtw
  refine ⟨chain_ext [e1, e2, e3, e4, e5], v5, ?_,
    by rw [push_length, push_length, push_length, hlen2, push_length]; omega⟩
  rw [Compiler.compactLookup_eq_bits]
  simpa only [batchLookupCircuit, batchLookupCircuit.withPadding, batchOrCircuit.withPadding,
    batchOrCircuit.outputs] using hres

end Cslib.Circuits.Boolean.DagState

/-! ### Search budgets at the broadcast root -/

namespace Cslib.Circuits.Boolean.Dag

open WordRAM.RegisterTrace
open scoped DagState

/-- **Search budgets at the broadcast root.** Let `D` have its children before their parents and
bounded wires, and let `K` be a valid cache for it. If the state after `DagState.buildBroadcast`
sits in `D`, then `Dag.outPreimagesDesc` lists at most one output of its root for every wire, and
the previous argument slot search at the root with fallback budget `budget` costs `4 * width + 12`
steps. The source and link families output only gate wires, so their append outputs each wire at
most once, and so does the final identity-and-values append. -/
theorem buildBroadcast_outPreBound_argPrevOk {D : Dag WireExpr SubstExpr Compiler.AugFamily}
    {K : DagCache} (hD : D.ChildrenEarlier) (hB : D.WiresBounded) (hK : K.Valid D)
    {budget count k width : ℕ} {st : DagState WireExpr SubstExpr Compiler.AugFamily}
    (hIn : (st.buildBroadcast count k width).1.InDag D) :
    D.OutPreBound K (st.buildBroadcast count k width).2 1 ∧
      D.ArgPrevOk K budget (st.buildBroadcast count k width).2 (4 * width + 12) := by
  dsimp only [DagState.buildBroadcast] at hIn ⊢
  peel_pushes hIn => [h1x, h2x, h3x, h4x, h5x, h6x, h7x, h8x, h9x, h10x, h11x, h12x]
  -- A node marked in `Dag.allGates` outputs no input wire.
  have noInput {i w : ℕ} (hAG : D.allGates.getD i false = true) (hw : w < D.inputs i) (o : ℕ) :
      (D.code i).2[o]? ≠ some w := fun ho =>
    hw.not_ge (allGates_spec hD hB.toGateOutputArities i hAG w (List.mem_of_getElem? ho))
  have hAGsrcs := allGates_pi hD h1x (by simp [DagCodeFamilyGates.outputsAllGates])
  have hAGrep := allGates_replicate hD h5x (allGates_propagate hD h4x)
  have hPreApp1 : D.OutPreBound K _ 1 := (outPreBound_append_disj hD hB hK h3x
    (outPreBound_pi_allGates_one h1x (by simp [DagCodeFamilyGates.outputsAllGates])
      fun t _ => by simp [DagCodeFamily.member, Compiler.AugFamily.memberCode])
    (outPreBound_pi_allGates_one h2x (by simp [DagCodeFamilyGates.outputsAllGates])
      fun t _ => by simp [DagCodeFamily.member, Compiler.AugFamily.memberCode]; split_ifs <;> simp)
    fun _ hw => .inl (noInput hAGsrcs ((hB.append _ _ _ _ h3x).1.symm ▸ hw))).mono (by omega)
  have hPreVals := outPreBound_comp_allGates (K := K) hD h8x (allGates_comp_left hD h7x hAGrep)
    (outPreBound_comp_allGates hD h7x hAGrep
      (outPreBound_replicate hD h5x (outPreBound_propagate h4x)))
  have hPreApp2 : D.OutPreBound K _ 1 := (outPreBound_append_disj hD hB hK h10x
    (outPreBound_wire_inj h9x fun _ _ _ _ h => by simpa using h) hPreVals
    fun _ hw => .inr (noInput (allGates_comp_left hD h8x (allGates_comp_left hD h7x hAGrep))
      (by rwa [D.inputs_of_getElem? h8x]))).mono (by omega)
  have hArgRep := argPrevOk_replicate hD h5x (argPrevOk_propagate (K := K) (budget := budget) h4x)
  have hArgScans := argPrevOk_comp_outPre hD hB hK h7x
    ((outPreBound_wire h6x (DagBroadcast.nondeg_scansWireExpr count width width)).mono
      (DagBroadcast.fanout_scansWireExpr count width width))
    (argPrevOk_wire h6x) hArgRep hArgRep.toInput
  have hArgVals := argPrevOk_comp_outPre hD hB hK h8x hPreApp1
    (argPrevOk_append hD h3x (argPrevOk_pi h1x) (argPrevOk_pi h2x)) hArgScans hArgScans.toInput
  have hArgOut := argPrevOk_wire (K := K) (budget := budget) h11x
  refine ⟨by simpa using outPreBound_comp hD h12x hPreApp2 (outPreBound_wire_inj h11x
    (DagBroadcast.injOn_eval_broadcastOutputExpr count (k + 1) width)), ?_⟩
  exact (argPrevOk_comp_outPre hD hB hK h12x hPreApp2
    (argPrevOk_append hD h10x (argPrevOk_wire h9x) hArgVals) hArgOut hArgOut.toInput).mono
      (by omega)

end Cslib.Circuits.Boolean.Dag
