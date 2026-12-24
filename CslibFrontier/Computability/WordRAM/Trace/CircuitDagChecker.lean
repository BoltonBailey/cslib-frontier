/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPureBuilder
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagBroadcast
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagWireAdvice
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagWireClock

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
