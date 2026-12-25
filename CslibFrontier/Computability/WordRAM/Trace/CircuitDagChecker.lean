/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPureBuilder
public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagSortLeaves
public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagSortSearch
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagBroadcast
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagWireAdvice
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagWireClock
import CslibFrontier.Computability.Circuit.Boolean.CircuitDagOutPreBound
import CslibFrontier.Tactic.StrideOmega

/-!
# Circuit-DAG builders for the memory checkers

This module gives `DagState` builders for the memory checkers of the register-trace compiler.
Each checker is a bitonic sorter on address-and-time keys followed by the adjacent-row checks,
possibly after a substitution that lays out fixed rows. The sorter is the shared builder
`DagState.buildBitonicSort`, so a checker on `2 ^ d` records takes a number of nodes linear in
`d`. The substitutions are `DagWires.adviceSubstSliceExpr`, `DagWires.readTraceExpr` and
`DagWires.commandExpr`.

The advice checker is built in a sliced form, `buildAdviceTraceCheckSlice`, whose substitution
`DagWires.adviceSubstSliceExpr` reads any slice of the advice lists. The slice enters only
through that substitution node. `buildAdviceTraceCheck` is this builder on the whole advice
lists, and `buildCheckMemorySlice` uses it to build the memory check `EventOutput.checkMemory`
on the outputs of a clock.

Each `_spec` theorem says that, from a valid state, the builder returns a state that is still
valid, has a node realizing the target circuit, and has exactly the stated number of new nodes.
The theorems other than those for `buildCheckMemorySlice` also say that the new state extends
the old one. The module also shows that `buildTraceCheck`, `buildAdviceTraceCheckSlice`,
`buildAdviceTraceCheck`, `buildAugmentedWriterCheck`, `buildCheckMemorySlice` and the routing
builders `buildBroadcast` and `buildRouteValues` of `CircuitDagBroadcast` are pure in the sense
of `PureBuilder`, so they extend every state.

Finally, it bounds the searches `Dag.outPreimagesDesc`, `Dag.argPrevDesc` and
`Dag.argPrevPredDesc` at the roots of `buildRouteValues` and `buildTraceCheck`. Their sorters come
from `DagState.buildSortTrace`, so `Dag.buildSortTrace_sortRootBudget` and
`Dag.buildSortTrace_predSearchComplete` and `Dag.buildSortTrace_predSearchUnrestricted` bound
them. The later steps list at most one output for every wire, and the predicate search passes
through them to the sorter (`Dag.PredSearchComplete.comp_allGates`,
`Dag.PredSearchUnrestricted.comp_allGates`).

## Main definitions

* `DagState.buildTraceCheck`: the memory checker `Probe.traceCheck`.
* `DagState.buildAdviceTraceCheckSlice`: the advice checker on a slice of the advice lists.
* `DagState.buildAdviceTraceCheck`: the checker with fixed advice rows,
  `Probe.adviceTraceCheck`.
* `DagState.buildAugmentedReadCheck`, `DagState.buildAugmentedWriterCheck`: the writer's checkers
  `Jobs.augmentedReadCheck` and `Jobs.augmentedWriterCheck`, for consecutive final read addresses.
* `DagState.buildCheckMemorySlice`: `EventOutput.checkMemory` on a slice of the advice lists.

## Main results

* `DagState.buildTraceCheck_spec`: `Probe.traceCheck d a w` in `11 + 39 * d` nodes.
* `DagState.buildAdviceTraceCheckSlice_spec`: the trace checker of depth
  `Nat.clog 2 (adviceLen + n)` after the substitution `DagWires.adviceSubstSliceSources` of the
  slice, in `13 + 39 * Nat.clog 2 (adviceLen + n)` nodes.
* `DagState.buildAdviceTraceCheck_spec`: `Probe.adviceTraceCheck a w n advice` in
  `13 + 39 * Nat.clog 2 (advice.length + n)` nodes.
* `DagState.buildAugmentedWriterCheck_spec`: `Jobs.augmentedWriterCheck a w d u n advice src dst`
  in `17 + 39 * Nat.clog 2 (advice.length + ((d + u) + n))` nodes, when the wire expression
  `srcE` evaluates to the command sources `src` and the final read addresses are
  `dst i = base + i`.
* `DagState.buildCheckMemorySlice_spec`: the clock outputs followed, on their probe bits, by the
  circuit of `DagState.buildAdviceTraceCheckSlice_spec`, in `18 + 39 * Nat.clog 2 (adviceLen + t)`
  nodes. On the whole advice lists this is `EventOutput.checkMemory`
  (`DagState.buildCheckMemorySlice_spec_full`).
* `Dag.buildRouteValues_outPreBound_argPrevOk`, `Dag.buildTraceCheck_outPreBound_argPrevOk`: at
  the roots of `buildRouteValues` and `buildTraceCheck` of depth `d`, `Dag.outPreimagesDesc` lists
  at most one output for every wire and the previous argument slot search costs
  `9 * d * d + 47 * d + 4 * width + 19` and `49 * d + 79` steps.
* `Dag.buildRouteValues_predSearchComplete`, `Dag.buildTraceCheck_predSearchComplete`: from
  depth one on, these roots are marked in `Dag.allGates` and the predicate search there meets
  `Dag.PredSearchComplete`; at the root of `buildTraceCheck` it also meets
  `Dag.PredSearchUnrestricted`.
* `Dag.buildTraceCheck_sortLeafSpec`: from depth one on, the sorter three compositions below the
  root of `buildTraceCheck` satisfies `Dag.SortLeafSpec`.
* `Dag.buildTraceCheck_sortGates`: the gates of the root of `buildTraceCheck` start with the gates
  of that sorter, and from depth one on the other gates and the outputs read only gate wires.
* `PureBuilder.buildTraceCheck`, `PureBuilder.buildAdviceTraceCheck`,
  `PureBuilder.buildAugmentedWriterCheck`, `PureBuilder.buildAdviceTraceCheckSlice`,
  `PureBuilder.buildCheckMemorySlice`, `PureBuilder.buildBroadcast`,
  `PureBuilder.buildRouteValues`: these builders are pure.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.DagState

open BitonicSort (arity)
open WordRAM WordRAM.RegisterTrace

variable {S : Type*}

/-! ### Builders for the memory checkers -/

-- The payload wiring of `Probe.traceCheck` is the value selection of `routeValuesCircuit`.
private theorem eval_answerWiringExpr_payloadPin (d k r : ℕ) (i : Fin (2 ^ d * r)) :
    (DagBroadcast.answerWiringExpr k r).eval i.val = (Probe.payloadPin d k r i).val := by
  rw [DagBroadcast.eval_answerWiringExpr (2 ^ d), Probe.payloadPin_val]
  simp [finProdFinEquiv_symm_apply, finProdFinEquiv_apply_val]

/-- Append `Probe.traceCheck d a w`: the bitonic sorter on the address-and-time keys, a wiring
that drops the keys, and the adjacent-row checks combined by a balanced tree of AND gates. -/
def buildTraceCheck (s : DagState WireExpr S Compiler.AugFamily) (d a w : ℕ) :
    DagState WireExpr S Compiler.AugFamily × ℕ :=
  let k := a + d
  let r := (a + (w + w)) + 1
  let inp := arity d * (k + r)
  let (s, srt) := s.buildBitonicSort (Fin.castAdd r : Fin k → Fin (k + r)) d
  let (s, pin) := s.push (.wire inp (2 ^ d * r) (DagBroadcast.answerWiringExpr k r))
  let (s, mid) := s.push (.comp inp pin srt)
  let (s, op) := s.push (.leaf 2 (Circuit.oneGate (σ := signature) .and id).code)
  let (s, unit) := s.push (.leaf (2 ^ d * r)
    (Formula.const (n := 2 ^ d * r) true).toCircuit.code)
  let (s, adj) := s.push (.balanced (2 ^ d * r) op unit (2 ^ d) (.adjacentRow (2 ^ d) a w))
  s.push (.comp inp adj mid)

/-- From a valid state, `buildTraceCheck` appends `11 + 39 * d` nodes and realizes the memory
checker `Probe.traceCheck d a w`. -/
theorem buildTraceCheck_spec [DagSubstMap S] {s : DagState WireExpr S Compiler.AugFamily}
    (hV : s.Valid) (d a w : ℕ) :
    let res := s.buildTraceCheck d a w
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (Probe.traceCheck d a w) ∧
      res.1.nodes.length = s.nodes.length + 11 + 39 * d := by
  dsimp only [buildTraceCheck]
  set k := a + d
  set r := (a + (w + w)) + 1
  obtain ⟨e1, v1, hsrt, hlen1⟩ := buildBitonicSort_spec hV (Fin.castAdd r : Fin k → Fin (k + r))
    (by omega) d
  dag_push e2 v2 hpin := push_wire v1 (DagBroadcast.answerWiringExpr k r) (Probe.payloadPin d k r)
    (eval_answerWiringExpr_payloadPin d k r)
  dag_push e3 v3 hmid := push_comp v2 (e2.has hsrt) hpin
  dag_push e4 v4 hop := push_leaf v3 (Circuit.oneGate (σ := signature) .and id)
  dag_push e5 v5 hunit := push_leaf v4 (Formula.const (n := 2 ^ d * r) true).toCircuit
  dag_push e6 v6 _hadj :=
    push_balanced v5 (.adjacentRow (2 ^ d) a w)
      (fun t : Fin (2 ^ d) => (Probe.rowCheck a w t).toCircuit)
      (e5.has hop) hunit (Compiler.AugFamily.member_adjacentRow_eq (2 ^ d) a w)
  have hadj : Has _ _ (Probe.adjacentCheck (2 ^ d) a w).toCircuit :=
    Compiler.AugFamily.realizes_adjacentCheck (push_getElem?_self _ _) (e5.has hop).lt_length
      hunit.lt_length ((e5.trans e6).has hop) (e6.has hunit)
  dag_push e7 v7 hres := push_comp v6 ((chain_ext [e4, e5, e6]).has hmid) hadj
  refine ⟨chain_ext [e1, e2, e3, e4, e5, e6, e7], v7, hres, ?_⟩
  simp only [push_length]
  dsimp only [r] at hlen1
  omega

/-- Append the advice trace checker with the advice read from the slices `addrs` and `vals`, which
start at entry `base` of `adviceLen` entries: the substitution `DagWires.adviceSubstSliceExpr`,
followed by the trace checker of depth `Nat.clog 2 (adviceLen + n)`. Returns the new state and
the root, and then the index of the substitution node. -/
def buildAdviceTraceCheckSlice (s : DagState WireExpr SubstExpr Compiler.AugFamily)
    (a w n adviceLen base : ℕ) (addrs vals : List ℕ) :
    (DagState WireExpr SubstExpr Compiler.AugFamily × ℕ) × ℕ :=
  let d := Nat.clog 2 (adviceLen + n)
  let inp := n * ((a + w) + 1)
  let mid := arity d * ((a + d) + ((a + (w + w)) + 1))
  let (s, sub) := s.push (.subst inp mid
    (Compiler.DagWires.adviceSubstSliceExpr a w adviceLen n base addrs vals))
  let (s, tc) := s.buildTraceCheck d a w
  (s.push (.comp inp tc sub), sub)

/-- From a valid state, `buildAdviceTraceCheckSlice` appends
`13 + 39 * Nat.clog 2 (adviceLen + n)` nodes and realizes the trace checker of depth
`Nat.clog 2 (adviceLen + n)` after the substitution `DagWires.adviceSubstSliceSources` of the
slice. -/
theorem buildAdviceTraceCheckSlice_spec {s : DagState WireExpr SubstExpr Compiler.AugFamily}
    (hV : s.Valid) (a w n adviceLen base : ℕ) (addrs vals : List ℕ) :
    let ((next, root), _) := s.buildAdviceTraceCheckSlice a w n adviceLen base addrs vals
    s.Extends next ∧ next.Valid ∧
      next.Has root ((Probe.traceCheck (Nat.clog 2 (adviceLen + n)) a w).comp (substituteCircuit
        (Compiler.DagWires.adviceSubstSliceSources a w adviceLen n base addrs vals))) ∧
      next.nodes.length = s.nodes.length + 13 + 39 * Nat.clog 2 (adviceLen + n) := by
  dsimp only [buildAdviceTraceCheckSlice]
  dag_push e1 v1 hsub := push_subst hV _ _
    (Compiler.DagWires.eval_adviceSubstSliceExpr a w adviceLen n base addrs vals)
  obtain ⟨e2, v2, htc, hlen2⟩ := buildTraceCheck_spec v1 (Nat.clog 2 (adviceLen + n)) a w
  dag_push e3 v3 hres := push_comp v2 (e2.has hsub) htc
  refine ⟨chain_ext [e1, e2, e3], v3, hres, ?_⟩
  simp only [push_length] at hlen2 ⊢
  omega

/-- Append `Probe.adviceTraceCheck a w n advice`: the sliced advice trace checker on the whole
advice lists. -/
def buildAdviceTraceCheck (s : DagState WireExpr SubstExpr Compiler.AugFamily) {a w : ℕ} (n : ℕ)
    (advice : List (Fin (2 ^ a) × Fin (2 ^ w))) :
    DagState WireExpr SubstExpr Compiler.AugFamily × ℕ :=
  (s.buildAdviceTraceCheckSlice a w n advice.length 0
    (advice.map (·.1.val)) (advice.map (·.2.val))).1

/-- From a valid state, `buildAdviceTraceCheck` appends `13 + 39 * Nat.clog 2 (advice.length + n)`
nodes and realizes `Probe.adviceTraceCheck a w n advice`. -/
theorem buildAdviceTraceCheck_spec {s : DagState WireExpr SubstExpr Compiler.AugFamily}
    (hV : s.Valid) {a w : ℕ} (n : ℕ) (advice : List (Fin (2 ^ a) × Fin (2 ^ w))) :
    let res := s.buildAdviceTraceCheck n advice
    s.Extends res.1 ∧ res.1.Valid ∧ res.1.Has res.2 (Probe.adviceTraceCheck a w n advice) ∧
      res.1.nodes.length = s.nodes.length + 13 + 39 * Nat.clog 2 (advice.length + n) := by
  obtain ⟨e, v, h, hlen⟩ := buildAdviceTraceCheckSlice_spec hV a w n advice.length 0
    (advice.map (·.1.val)) (advice.map (·.2.val))
  rw [Compiler.DagWires.adviceSubstSliceSources_full] at h
  exact ⟨e, v, h, hlen⟩

/-- Append `Jobs.augmentedReadCheck a w u n advice addr` for the consecutive final read addresses
`addr i = base + i`: the substitution `DagWires.readTraceExpr`, which appends one read row per
final read, followed by the advice trace checker on `u + n` records. -/
def buildAugmentedReadCheck (s : DagState WireExpr SubstExpr Compiler.AugFamily) {a w : ℕ}
    (u n : ℕ) (advice : List (Fin (2 ^ a) × Fin (2 ^ (w + 1)))) (base : ℕ) :
    DagState WireExpr SubstExpr Compiler.AugFamily × ℕ :=
  let inp := u * ((a + (w + 1)) + 1) + n
  let mid := (u + n) * ((a + (w + 1)) + 1)
  let (s, sub) := s.push (.subst inp mid (Compiler.DagWires.readTraceExpr a w u base))
  let (s, atc) := s.buildAdviceTraceCheck (u + n) advice
  s.push (.comp inp atc sub)

/-- From a valid state, `buildAugmentedReadCheck` appends
`15 + 39 * Nat.clog 2 (advice.length + (u + n))` nodes and realizes
`Jobs.augmentedReadCheck a w u n advice addr` when `addr i = base + i` for every `i`. -/
private theorem buildAugmentedReadCheck_spec
    {s : DagState WireExpr SubstExpr Compiler.AugFamily} (hV : s.Valid) {a w : ℕ} (u n : ℕ)
    (advice : List (Fin (2 ^ a) × Fin (2 ^ (w + 1)))) (addr : Fin n → Fin (2 ^ a)) (base : ℕ)
    (haddr : ∀ i : Fin n, (addr i).val = base + i.val) :
    let res := s.buildAugmentedReadCheck u n advice base
    s.Extends res.1 ∧ res.1.Valid ∧
      res.1.Has res.2 (Jobs.augmentedReadCheck a w u n advice addr) ∧
      res.1.nodes.length = s.nodes.length + 15 + 39 * Nat.clog 2 (advice.length + (u + n)) := by
  dsimp only [buildAugmentedReadCheck]
  dag_push e1 v1 hsub :=
    push_subst hV (Compiler.DagWires.readTraceExpr a w u base) (Jobs.readTracePins addr)
      (Compiler.DagWires.eval_readTraceExpr addr haddr)
  obtain ⟨e2, v2, hatc, hlen2⟩ := buildAdviceTraceCheck_spec v1 (u + n) advice
  dag_push e3 v3 hres := push_comp v2 (e2.has hsub) hatc
  refine ⟨chain_ext [e1, e2, e3], v3, hres, ?_⟩
  simp only [push_length] at hlen2 ⊢
  omega

/-- Append `Jobs.augmentedWriterCheck a w d u n advice src dst` for command sources described by
the wire expression `srcE` and the consecutive final read addresses `dst i = base + i`: the
substitution `DagWires.commandExpr`, which prepends one write row per command, followed by the
augmented read checker on `d + u` records. -/
def buildAugmentedWriterCheck (s : DagState WireExpr SubstExpr Compiler.AugFamily) {a w : ℕ}
    (d u n : ℕ) (advice : List (Fin (2 ^ a) × Fin (2 ^ (w + 1)))) (srcE : WireExpr) (base : ℕ) :
    DagState WireExpr SubstExpr Compiler.AugFamily × ℕ :=
  let inp := d + (u * ((a + (w + 1)) + 1) + n)
  let mid := (d + u) * ((a + (w + 1)) + 1) + n
  let (s, sub) := s.push (.subst inp mid (Compiler.DagWires.commandExpr a w d u srcE))
  let (s, rc) := s.buildAugmentedReadCheck (d + u) n advice base
  s.push (.comp inp rc sub)

/-- From a valid state, `buildAugmentedWriterCheck` appends
`17 + 39 * Nat.clog 2 (advice.length + ((d + u) + n))` nodes and realizes
`Jobs.augmentedWriterCheck a w d u n advice src dst`, provided `srcE` evaluates to `src i` at
every `i` and `dst i = base + i` for every `i`. -/
theorem buildAugmentedWriterCheck_spec {s : DagState WireExpr SubstExpr Compiler.AugFamily}
    (hV : s.Valid) {a w : ℕ} (d u n : ℕ) (advice : List (Fin (2 ^ a) × Fin (2 ^ (w + 1))))
    (src : Fin d → Fin (2 ^ a)) (srcE : WireExpr)
    (hsrc : ∀ i : Fin d, srcE.eval i.val = (src i).val)
    (dst : Fin n → Fin (2 ^ a)) (base : ℕ) (hdst : ∀ i : Fin n, (dst i).val = base + i.val) :
    let res := s.buildAugmentedWriterCheck d u n advice srcE base
    s.Extends res.1 ∧ res.1.Valid ∧
      res.1.Has res.2 (Jobs.augmentedWriterCheck a w d u n advice src dst) ∧
      res.1.nodes.length =
        s.nodes.length + 17 + 39 * Nat.clog 2 (advice.length + ((d + u) + n)) := by
  dsimp only [buildAugmentedWriterCheck]
  dag_push e1 v1 hsub :=
    push_subst hV (Compiler.DagWires.commandExpr a w d u srcE) (Jobs.commandPins src)
      (Compiler.DagWires.eval_commandExpr src hsrc)
  obtain ⟨e2, v2, hrc, hlen2⟩ := buildAugmentedReadCheck_spec v1 (d + u) n advice dst base hdst
  dag_push e3 v3 hres := push_comp v2 (e2.has hsub) hrc
  refine ⟨chain_ext [e1, e2, e3], v3, hres, ?_⟩
  simp only [push_length] at hlen2 ⊢
  omega

/-! ### The memory check on a slice of the advice -/

/-- Append `EventOutput.checkMemory` with the advice read from the slices `addrs` and `vals`, on
the clock outputs at node `out`: the sliced advice trace checker on the probe bits, appended to
the clock outputs. Returns the new state and the root, and then the index of the substitution
node. -/
def buildCheckMemorySlice (s : DagState WireExpr SubstExpr Compiler.AugFamily)
    (n checks t w adviceLen base : ℕ) (addrs vals : List ℕ) (out : ℕ) :
    (DagState WireExpr SubstExpr Compiler.AugFamily × ℕ) × ℕ :=
  let outW := checks + t * Compiler.EventOutput.outputWidth w
  let (s, idOut) := s.push (.wire outW outW WireExpr.idE)
  let (s, pins) := s.push (.wire outW (t * Compiler.EventOutput.probeWidth w)
    (Compiler.DagWires.probePinsExpr checks w))
  let ((s, atc), subIdx) := s.buildAdviceTraceCheckSlice (w + 1) w t adviceLen base addrs vals
  let (s, chk) := s.push (.comp outW atc pins)
  let (s, app) := s.push (.append outW idOut chk)
  (s.push (.comp n app out), subIdx)

/-- From a valid state whose node `out` realizes the clock outputs `Cout`,
`buildCheckMemorySlice` appends `18 + 39 * Nat.clog 2 (adviceLen + t)` nodes and realizes the
clock outputs followed, on their probe bits, by the trace checker of depth
`Nat.clog 2 (adviceLen + t)` after the substitution `DagWires.adviceSubstSliceSources` of the
slice. -/
theorem buildCheckMemorySlice_spec {s : DagState WireExpr SubstExpr Compiler.AugFamily}
    (hV : s.Valid) {n checks t w : ℕ} (adviceLen base : ℕ) (addrs vals : List ℕ) {out : ℕ}
    {Cout : Circuit signature n (checks + t * Compiler.EventOutput.outputWidth w)}
    (hout : s.Has out Cout) :
    let ((next, root), _) := s.buildCheckMemorySlice n checks t w adviceLen base addrs vals out
    next.Valid ∧
      next.Has root
        (((Circuit.id signature (checks + t * Compiler.EventOutput.outputWidth w)).append
          (((Probe.traceCheck (Nat.clog 2 (adviceLen + t)) (w + 1) w).comp (substituteCircuit
            (Compiler.DagWires.adviceSubstSliceSources (w + 1) w adviceLen t base addrs vals))).comp
            (Circuit.wiring signature (Compiler.EventOutput.probePins checks t w)))).comp Cout) ∧
      next.nodes.length = s.nodes.length + 18 + 39 * Nat.clog 2 (adviceLen + t) := by
  dsimp only [buildCheckMemorySlice]
  dag_push e1 v1 hidOut := push_id hV (checks + t * Compiler.EventOutput.outputWidth w)
  dag_push e2 v2 hpins := push_wire_of_realizes v1 (Compiler.DagWires.probePinsExpr checks w) _
    (Dag.realizes_probePins (t := t) (push_getElem?_self _ _))
  -- Name the parts of the sliced checker's result, so that its node count stays one atom.
  have h3 := buildAdviceTraceCheckSlice_spec v2 (w + 1) w t adviceLen base addrs vals
  split at h3
  rename_i hX
  simp only [hX]
  obtain ⟨e3, v3, hatc, hlen3⟩ := h3
  dag_push e4 v4 hchk := push_comp v3 (e3.has hpins) hatc
  dag_push e5 v5 happ := push_append v4 ((chain_ext [e2, e3, e4]).has hidOut) hchk
  obtain ⟨v6, hres⟩ := push_comp v5 ((chain_ext [e1, e2, e3, e4, e5]).has hout) happ
  refine ⟨v6, hres, ?_⟩
  simp only [push_length] at hlen3 ⊢
  omega

/-- From a valid state whose node `out` realizes `Cout`, `buildCheckMemorySlice` on the whole
advice lists appends `18 + 39 * Nat.clog 2 (advice.length + t)` nodes and realizes
`EventOutput.checkMemory advice Cout`. -/
theorem buildCheckMemorySlice_spec_full {s : DagState WireExpr SubstExpr Compiler.AugFamily}
    (hV : s.Valid) {n checks t w out : ℕ} (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    {Cout : Circuit signature n (checks + t * Compiler.EventOutput.outputWidth w)}
    (hout : s.Has out Cout) :
    let ((next, root), _) := s.buildCheckMemorySlice n checks t w advice.length 0
      (advice.map (·.1.val)) (advice.map (·.2.val)) out
    next.Valid ∧ next.Has root (Compiler.EventOutput.checkMemory advice Cout) ∧
      next.nodes.length = s.nodes.length + 18 + 39 * Nat.clog 2 (advice.length + t) := by
  obtain ⟨v, hres, hlen⟩ := buildCheckMemorySlice_spec hV advice.length 0
    (advice.map (·.1.val)) (advice.map (·.2.val)) hout
  rw [Compiler.DagWires.adviceSubstSliceSources_full] at hres
  exact ⟨v, hres, hlen⟩

end Cslib.Circuits.Boolean.DagState

/-! ### The checker and routing builders are pure -/

namespace Cslib.Circuits.Boolean.PureBuilder

open WordRAM.RegisterTrace

variable {S : Type*}

section

attribute [local simp] DagState.push

/-- `DagState.buildTraceCheck` is pure. -/
theorem buildTraceCheck (d a w : ℕ) :
    PureBuilder (fun s : DagState WireExpr S Compiler.AugFamily => s.buildTraceCheck d a w) := by
  choose _ _ hsort using @buildSortTrace S Compiler.AugFamily
  exact of_eq fun _ => by simp [DagState.buildTraceCheck, DagState.buildBitonicSort, hsort]

/-- `DagState.buildAugmentedWriterCheck` is pure. -/
theorem buildAugmentedWriterCheck {a w : ℕ} (d u n : ℕ)
    (advice : List (Fin (2 ^ a) × Fin (2 ^ (w + 1)))) (srcE : WireExpr) (base : ℕ) :
    PureBuilder (fun s : DagState WireExpr SubstExpr Compiler.AugFamily =>
      s.buildAugmentedWriterCheck d u n advice srcE base) := by
  choose _ _ htc using @buildTraceCheck SubstExpr
  exact of_eq fun _ => by
    simp [DagState.buildAugmentedWriterCheck, DagState.buildAugmentedReadCheck,
      DagState.buildAdviceTraceCheck, DagState.buildAdviceTraceCheckSlice, htc]

/-- `DagState.buildAdviceTraceCheckSlice`, without the index of its substitution node, is
pure. -/
theorem buildAdviceTraceCheckSlice (a w n adviceLen base : ℕ) (addrs vals : List ℕ) :
    PureBuilder (fun s : DagState WireExpr SubstExpr Compiler.AugFamily =>
      (s.buildAdviceTraceCheckSlice a w n adviceLen base addrs vals).1) := by
  choose _ _ htc using @buildTraceCheck SubstExpr
  exact of_eq fun _ => by simp [DagState.buildAdviceTraceCheckSlice, htc]

/-- `DagState.buildAdviceTraceCheck` is pure. -/
theorem buildAdviceTraceCheck {a w : ℕ} (n : ℕ) (advice : List (Fin (2 ^ a) × Fin (2 ^ w))) :
    PureBuilder (fun s : DagState WireExpr SubstExpr Compiler.AugFamily =>
      s.buildAdviceTraceCheck n advice) :=
  buildAdviceTraceCheckSlice a w n advice.length 0 _ _

/-- `DagState.buildCheckMemorySlice`, without the index of its substitution node, is pure. -/
theorem buildCheckMemorySlice (n checks t w adviceLen base : ℕ) (addrs vals : List ℕ)
    (out : ℕ) :
    PureBuilder (fun s : DagState WireExpr SubstExpr Compiler.AugFamily =>
      (s.buildCheckMemorySlice n checks t w adviceLen base addrs vals out).1) := by
  choose _ _ htc using @buildTraceCheck SubstExpr
  exact of_eq fun _ => by
    simp [DagState.buildCheckMemorySlice, DagState.buildAdviceTraceCheckSlice, htc]

/-- `DagState.buildBroadcast` is pure. -/
theorem buildBroadcast (count k width : ℕ) :
    PureBuilder (fun s : DagState WireExpr S Compiler.AugFamily =>
      s.buildBroadcast count k width) :=
  of_eq fun _ => by simp [DagState.buildBroadcast]

/-- `DagState.buildRouteValues` is pure. -/
theorem buildRouteValues (k d width : ℕ) :
    PureBuilder (fun s : DagState WireExpr S Compiler.AugFamily =>
      s.buildRouteValues k d width) := by
  choose _ _ hsort using @buildSortTrace S Compiler.AugFamily
  choose _ _ hbcast using @buildBroadcast S
  choose _ _ hunsort using @buildUnsort S Compiler.AugFamily
  exact of_eq fun _ => by simp [DagState.buildRouteValues, hsort, hbcast, hunsort]

end

end Cslib.Circuits.Boolean.PureBuilder

/-! ### Search budgets at the routing and checker roots -/

namespace Cslib.Circuits.Boolean.Dag

open BitonicSort (arity)
open WordRAM.RegisterTrace
open scoped DagState

variable {D : Dag WireExpr SubstExpr Compiler.AugFamily} {K : DagCache}

/-- **Search budgets at the value routing root.** Let `D` have its children before their parents
and bounded wires, and let `K` be a valid cache for it. If the state after
`DagState.buildRouteValues` of depth `d` sits in `D`, then `Dag.outPreimagesDesc` lists at most
one output of its root for every wire, and the previous argument slot search at the root with
fallback budget `budget` costs `9 * d * d + 47 * d + 4 * width + 19` steps. -/
theorem buildRouteValues_outPreBound_argPrevOk (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) {budget k d width : ℕ}
    {st : DagState WireExpr SubstExpr Compiler.AugFamily}
    (hIn : (st.buildRouteValues k d width).1.InDag D) :
    let i := (st.buildRouteValues k d width).2
    D.OutPreBound K i 1 ∧ D.ArgPrevOk K budget i (9 * d * d + 47 * d + 4 * width + 19) := by
  dsimp only [DagState.buildRouteValues] at hIn ⊢
  peel_pushes hIn => [h9x]
  have hIn7 := ((PureBuilder.buildUnsort width d).extends _).inDag hIn
  peel_pushes hIn7 => [h3x, h4x, h5x, h6x, h7x]
  have hIn1 := ((PureBuilder.buildBroadcast (arity d) k width).extends _).inDag hIn7
  have hST := buildSortTrace_sortRootBudget hD hB hK (budget := budget) hIn1
  obtain ⟨hPbc, hAbc⟩ := buildBroadcast_outPreBound_argPrevOk hD hB hK (budget := budget) hIn7
  obtain ⟨hPus, hAus⟩ := buildUnsort_outPreBound_argPrevOk hD hB hK (budget := budget) hIn
  have hPaw : D.OutPreBound K _ 1 := outPreBound_wire_inj h3x fun _ _ _ _ heq =>
    (DagBroadcast.strictMono_answerWiringExpr (k + 1) width).injective heq
  have hAaw := argPrevOk_wire (K := K) (budget := budget) h3x
  have hPans : D.OutPreBound K _ 1 := (outPreBound_comp hD h4x hPbc hPaw).mono (by simp)
  have hAans := argPrevOk_comp_outPre hD hB hK h4x hPbc hAbc hAaw hAaw.toInput
  have hPidn : D.OutPreBound K _ 1 := outPreBound_wire_inj h5x fun _ _ _ _ h => by simpa using h
  have hPpar : D.OutPreBound K _ 1 := (outPreBound_parallel hD h6x hPidn hPans).mono (by simp)
  have hApar := argPrevOk_parallel hD h6x (argPrevOk_wire (K := K) (budget := budget) h5x) hAans
  have hPmid : D.OutPreBound K _ 1 :=
    (outPreBound_comp hD h7x hST.outPreBound hPpar).mono (by simp)
  have hAmid := argPrevOk_comp_outPre hD hB hK h7x hST.outPreBound hST.argPrevOk hApar
    hApar.toInput
  exact ⟨(outPreBound_comp hD h9x hPmid hPus).mono (by simp),
    (argPrevOk_comp_outPre hD hB hK h9x hPmid hAmid hAus hAus.toInput).mono (by stride_omega)⟩

/-- **Complete search at the value routing root.** Let `D` have its children before their parents
and bounded wires, let `K` be a valid cache for it, and let `1 ≤ d`. If the state after
`DagState.buildRouteValues` of depth `d` sits in `D`, then its root is marked in `Dag.allGates`,
and the predicate search there meets `Dag.PredSearchComplete` for the `2 ^ (d - 1)` comparator
leaves of its sorter, on records of `k + 1 + width` wires. -/
theorem buildRouteValues_predSearchComplete (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) {k d width : ℕ} (hd : 1 ≤ d)
    {st : DagState WireExpr SubstExpr Compiler.AugFamily}
    (hIn : (st.buildRouteValues k d width).1.InDag D) :
    let i := (st.buildRouteValues k d width).2
    D.allGates.getD i false = true ∧ D.PredSearchComplete K i (k + 1 + width) (2 ^ (d - 1)) := by
  dsimp only [DagState.buildRouteValues] at hIn ⊢
  peel_pushes hIn => [h9x]
  have hIn7 := ((PureBuilder.buildUnsort width d).extends _).inDag hIn
  peel_pushes hIn7 => [_h3x, _h4x, _h5x, _h6x, h7x]
  have hIn1 := ((PureBuilder.buildBroadcast (arity d) k width).extends _).inDag hIn7
  have hAG := (buildSortTrace_sortRootBudget hD hB hK (budget := 0) hIn1).allGates hd
  exact ⟨allGates_comp_right hD h9x (allGates_comp_right hD h7x hAG),
    .comp_allGates hD h9x (allGates_comp_right hD h7x hAG)
      (.comp_allGates hD h7x hAG (buildSortTrace_predSearchComplete hD hB hK hd hIn1))⟩

/-- The balanced tree of adjacent-row checks that `DagState.buildTraceCheck` appends has one output
when its operator node has one. -/
theorem outputCount_adjacentRow (hD : D.ChildrenEarlier) (hK : K.Valid D) {i n op unit d a w : ℕ}
    (hx : D.nodes[i]? = some (.balanced n op unit (2 ^ d) (.adjacentRow (2 ^ d) a w)))
    (hop : K.outputCount op = 1) : K.outputCount i = 1 :=
  ((hK _).2.1.trans (congrArg (List.length ∘ Prod.snd) (hD.code_eq hx))).trans
    (show _ = 1 by
      rw [Function.comp_apply, DagNode.eval, List.range_eq_range', ← dagBalancedRange,
        ← dagBalOutputs_eq (h := Nat.two_pow_pos d)]
      unfold dagBalOutputs
      split_ifs
      · simp [DagCodeFamilySums.memberOutputSum, Compiler.AugFamily.outputSum]
      · exact (hK _).2.1.symm.trans hop)

/-- **Search budgets at the memory checker root.** Let `D` have its children before their parents
and bounded wires, and let `K` be a valid cache for it. If the state after
`DagState.buildTraceCheck` of depth `d` sits in `D`, then `Dag.outPreimagesDesc` lists at most one
output of its root for every wire, and the previous argument slot search at the root with
fallback budget `budget` costs `49 * d + 79` steps. -/
theorem buildTraceCheck_outPreBound_argPrevOk (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) {budget d a w : ℕ} {st : DagState WireExpr SubstExpr Compiler.AugFamily}
    (hIn : (st.buildTraceCheck d a w).1.InDag D) :
    let i := (st.buildTraceCheck d a w).2
    D.OutPreBound K i 1 ∧ D.ArgPrevOk K budget i (49 * d + 79) := by
  dsimp only [DagState.buildTraceCheck, DagState.buildBitonicSort] at hIn ⊢
  peel_pushes hIn => [h1x, h2x, h3x, h4x, h5x, _h6x, h7x, h8x]
  have hST := buildSortTrace_sortRootBudget hD hB hK (budget := budget) hIn
  have hPsh : D.OutPreBound K _ 1 :=
    (outPreBound_wire h1x (by simp [WireExpr.Nondeg])).mono (by simp [WireExpr.fanout])
  have hAsh := argPrevOk_wire (K := K) (budget := budget) h1x
  have hPsrt : D.OutPreBound K _ 1 :=
    (outPreBound_comp hD h2x hST.outPreBound hPsh).mono (by simp)
  have hAsrt := argPrevOk_comp_outPre hD hB hK h2x hST.outPreBound hST.argPrevOk hAsh
    hAsh.toInput
  have hPpin : D.OutPreBound K _ 1 := outPreBound_wire_inj h3x fun _ _ _ _ heq =>
    (DagBroadcast.strictMono_answerWiringExpr (a + d) ((a + (w + w)) + 1)).injective heq
  have hApin := argPrevOk_wire (K := K) (budget := budget) h3x
  have hPmid : D.OutPreBound K _ 1 := (outPreBound_comp hD h4x hPsrt hPpin).mono (by simp)
  have hAmid := argPrevOk_comp_outPre hD hB hK h4x hPsrt hAsrt hApin hApin.toInput
  have hOpOut := ((hK _).2.1.trans (congrArg (List.length ∘ Prod.snd) (hD.code_eq h5x))).trans
    (show _ = 1 by simp [DagNode.eval, Circuit.code_oneGate])
  have hAdjOut := outputCount_adjacentRow hD hK h7x hOpOut
  have hPadj : D.OutPreBound K _ 1 :=
    (outPreBound_balanced h7x (Nat.two_pow_pos d)).mono hAdjOut.le
  have hAadj := argPrevOk_balanced_one (B := 2) hD h7x (Nat.two_pow_pos d) hOpOut
    (fun _ _ => by simp [DagCodeFamily.member, Compiler.AugFamily.memberCode])
    (fun _ _ => (List.length_filter_le _ _).trans
      (by simp [DagCodeFamilyPrev.inputMembers, Compiler.AugFamily.inputMembers]))
    (argPrevOk_leaf (K := K) (budget := budget) h5x)
  refine ⟨(outPreBound_comp hD h8x hPmid hPadj).mono (by simp),
    (argPrevOk_comp_outPre hD hB hK h8x hPmid hAmid hAadj hAadj.toInput).mono ?_⟩
  simp only [dagBalFuel, Nat.log_pow Nat.one_lt_two, show max 1 (3 * 2) = 6 from rfl]
  omega

/-- **Complete search at the memory checker root.** Let `D` have its children before their parents
and bounded wires, let `K` be a valid cache for it, and let `1 ≤ d`. If the state after
`DagState.buildTraceCheck` of depth `d` sits in `D`, then its root is marked in `Dag.allGates`,
and the predicate search there meets `Dag.PredSearchComplete` and `Dag.PredSearchUnrestricted`
for the `2 ^ (d - 1)` comparator leaves of its sorter, on records of
`(a + d) + ((a + (w + w)) + 1)` wires. -/
theorem buildTraceCheck_predSearchComplete (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) {d a w : ℕ} (hd : 1 ≤ d)
    {st : DagState WireExpr SubstExpr Compiler.AugFamily}
    (hIn : (st.buildTraceCheck d a w).1.InDag D) :
    let i := (st.buildTraceCheck d a w).2
    let RW := (a + d) + ((a + (w + w)) + 1)
    D.allGates.getD i false = true ∧ D.PredSearchComplete K i RW (2 ^ (d - 1)) ∧
      D.PredSearchUnrestricted K i RW (2 ^ (d - 1)) := by
  dsimp only [DagState.buildTraceCheck, DagState.buildBitonicSort] at hIn ⊢
  peel_pushes hIn => [_h1x, h2x, _h3x, h4x, _h5x, _h6x, _h7x, h8x]
  have hAG := (buildSortTrace_sortRootBudget hD hB hK (budget := 0) hIn).allGates hd
  have hAGsrt := allGates_comp_right hD h2x hAG
  have hAGmid := allGates_comp_right hD h4x hAGsrt
  exact ⟨allGates_comp_right hD h8x hAGmid, .comp_allGates hD h8x hAGmid
    (.comp_allGates hD h4x hAGsrt (.comp_allGates hD h2x hAG
      (buildSortTrace_predSearchComplete hD hB hK hd hIn))), .comp_allGates hD h8x hAGmid
    (.comp_allGates hD h4x hAGsrt (.comp_allGates hD h2x hAG
      (buildSortTrace_predSearchUnrestricted hD hB hK (by omega) hd hIn)))⟩

/-- **Sorter of the memory checker.** Let `D` have its children before their parents and satisfy
`Dag.GateOutputArities`, let `K` be a valid cache for it, and let `1 ≤ d`. If the state after
`DagState.buildTraceCheck` of depth `d` sits in `D`, then following the earlier parts of three
compositions from its root reaches the root of its sorter, which satisfies `Dag.SortLeafSpec` at
depth `d` on records of `(a + d) + ((a + (w + w)) + 1)` wires. -/
theorem buildTraceCheck_sortLeafSpec (hD : D.ChildrenEarlier) (hA : D.GateOutputArities)
    (hK : K.Valid D) {d a w : ℕ} (hd : 1 ≤ d)
    {st : DagState WireExpr SubstExpr Compiler.AugFamily}
    (hIn : (st.buildTraceCheck d a w).1.InDag D) :
    ∃ mid srt sort, compChild? D Prod.snd (st.buildTraceCheck d a w).2 = some mid ∧
      compChild? D Prod.snd mid = some srt ∧ compChild? D Prod.snd srt = some sort ∧
      SortLeafSpec D K ((a + d) + ((a + (w + w)) + 1)) d sort := by
  dsimp only [DagState.buildTraceCheck, DagState.buildBitonicSort] at hIn ⊢
  peel_pushes hIn => [_h1x, h2x, _h3x, h4x, _h5x, _h6x, _h7x, h8x]
  simp only [compChild?, h8x, h4x, h2x, Option.some.injEq, exists_and_left, exists_eq_left']
  exact buildSortTrace_sortLeafSpec hD hA hK hd hIn

/-- **Gates of the memory checker.** Let `D` have its children before their parents and bounded
wires. If the state after `DagState.buildTraceCheck` of depth `d` sits in `D`, then following the
earlier parts of three compositions from its root reaches the root of its sorter, and the gates of
the root are the gates of the sorter followed by further gates `rest`. From depth one on, the gates
of `rest` and the outputs of the root read only gate wires, at or above the
`arity d * ((a + d) + ((a + (w + w)) + 1))` inputs of the root. -/
theorem buildTraceCheck_sortGates (hD : D.ChildrenEarlier) (hB : D.WiresBounded) {d a w : ℕ}
    {st : DagState WireExpr SubstExpr Compiler.AugFamily}
    (hIn : (st.buildTraceCheck d a w).1.InDag D) :
    let i := (st.buildTraceCheck d a w).2
    ∃ mid srt sort rest, compChild? D Prod.snd i = some mid ∧ compChild? D Prod.snd mid = some srt ∧
      compChild? D Prod.snd srt = some sort ∧ (D.code i).1 = (D.code sort).1 ++ rest ∧
      (1 ≤ d → (∀ g ∈ rest, ∀ u ∈ g.2, arity d * ((a + d) + ((a + (w + w)) + 1)) ≤ u) ∧
        ∀ u ∈ (D.code i).2, arity d * ((a + d) + ((a + (w + w)) + 1)) ≤ u) := by
  dsimp only [DagState.buildTraceCheck, DagState.buildBitonicSort] at hIn ⊢
  peel_pushes hIn => [h1x, h2x, h3x, h4x, _h5x, _h6x, _h7x, h8x]
  refine ⟨_, _, _, ?rest, by rw [compChild?, h8x], by rw [compChild?, h4x],
    by rw [compChild?, h2x], ?code, fun hd => ?bound⟩
  case code =>
    rw [hD.code_eq h8x, DagNode.eval, Boolean.compCode, Circuit.compCode,
      code_comp_wire_fst hD h4x h3x, code_comp_wire_fst hD h2x h1x]
  case bound =>
    have hAG := (buildSortTrace_sortRootBudget hD hB D.cache_valid (budget := 0) hIn).allGates hd
    have hAGmid := allGates_comp_right hD h4x (allGates_comp_right hD h2x hAG)
    have hge := le_compCodeWire_of_allGates hD hB.toGateOutputArities hAGmid
    have hout := allGates_spec hD hB.toGateOutputArities _ (allGates_comp_right hD h8x hAGmid)
    rw [D.inputs_of_getElem? h4x, DagNode.inputs] at hge
    rw [D.inputs_of_getElem? h8x, DagNode.inputs] at hout
    refine ⟨fun g hg u hu => ?_, hout⟩
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp hg
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hu
    exact hge v

end Cslib.Circuits.Boolean.Dag
