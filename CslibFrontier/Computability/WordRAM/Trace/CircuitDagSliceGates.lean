/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagAdviceSlice
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagAugmentedSearch
public import CslibFrontier.Computability.WordRAM.Trace.CircuitDagUpstream
import CslibFrontier.Tactic.StrideOmega

/-!
# Gate and port locality of advice slices of the augmented circuit DAG

`augmentedDagSlice` builds the circuit DAG of the augmented public circuit from a slice
`(base, addrs, vals)` of the advice of the public clock's memory check. The slice enters only
through the substitution node at `augmentedDagAdviceSubIdx t p`, whose outputs feed the memory
checker `Probe.traceCheck`. This file writes the gate list of the root as the gates of the
public clock, the two constant gates, the gates of the memory checker relabelled through the
substitution, and the gates of the writer and of the final check. From depth one on, the outputs
of the memory checker are gate wires, so these last gates do not depend on the slice.

The gates of the memory checker start with those of its traced sorter, which split into the
comparator leaves of `Dag.SortLeafSpec`; a gate of a leaf reads only the two records of that leaf.
So from depth one on, a window of gates of the root reads, of the slice, only the advice rows of the
leaves it meets, which `adviceGateSliceRange` computes from the empty slice. On these rows the
window's gates, as `Dag.gateDesc` describes them, agree with those of the DAG on the whole advice.

The same holds for the consumers of the root, its argument slots and then its outputs, but their
ports also depend on the previous consumer of the same wire. Two slices change only the argument
slots of the sorter, and only between the two constant gates, and every leaf reads both constants.
The rows that `adviceLinkSliceRange` computes for a window of consumers cover one more leaf than the
window meets, so inside the window every wire has the same previous consumer on that slice as on
the whole advice. When `2 ≤ t`, the last leaf reads no advice row, so every wire also has the same
previous consumer on any two slices at every cutoff past the sorter. With a search budget of at
least three and a step budget of at least `augRemBound`, the budgeted searches of
`Dag.upstreamWith` find these previous consumers, so `Dag.pairWordsWith` and `Dag.terminalPortWith`
give the words and ports of `PairSweep` on the whole advice.

## Main results

* `augmentedDagSlice_clock_trace`: the gates and argument slots of the public clock's event
  circuitry, node `augmentedDagAdviceSubIdx t p - 3`, and those of the traced sorter fit in the
  root.
* `augmentedDagSlice_gateDesc_eq`: when `2 ≤ adviceLen + t`, on the slice that
  `adviceGateSliceRange` computes for a window of gates of the root, `Dag.gateDesc` at the root
  agrees on the window with the DAG of the whole advice.
* `augmentedDagSlice_terminalPortWith_eq_upstream`: when `0 < r`, `2 ≤ t`, the writer fits, the
  budget is at least three and the step budget at least `augRemBound`, on any slice of the advice
  `Dag.terminalPortWith` at the root gives the ports `PairSweep.upstream` of
  `PublicCount.augmentedGraphCircuit` after all its consumers.
* `augmentedDagSlice_pairWordsWith_eq_pairWords`: when `0 < r`, `0 < t`, `2 ≤ advice.length + t`,
  the writer fits and the budgets are as above, on the slice that `adviceLinkSliceRange` computes
  for a window of consumers of the root, `Dag.pairWordsWith` at the root gives the words
  `PairSweep.pairWords` of that circuit at every consumer `k < L.count` of the window.
-/
public section

namespace Cslib.WordRAM.RegisterTrace.Compiler

open Circuits Circuits.Boolean Circuits.Boolean.Dag Circuits.Boolean.DagState
open BitonicSort (arity)
open Jobs PublicCount RowAdjacency

local notation "Code" => List (Circuits.Boolean.Op × List ℕ) × List ℕ

/-! ### The root code as a function of the substitution -/

/-- The codes of `augmentedDagSlice` that do not depend on the slice, with the input and output
counts that join them: the event circuitry `orig` of the public clock on `x` inputs, its `outputs`
clock outputs, the probe pins `pins` of the memory check on `probeWidth` wires, the memory checker
`trace` on `traceWidth` wires, the writer's clock composed with its input wiring, the wiring
`reads` of the `inputs - (x + y)` proposed reads, and the final check `check`. -/
private structure SliceSpine where
  x : ℕ
  y : ℕ
  inputs : ℕ
  outputs : ℕ
  probeWidth : ℕ
  traceWidth : ℕ
  orig : Code
  pins : List ℕ
  trace : Code
  writer : Code
  reads : List ℕ
  check : Code

namespace SliceSpine

/-- The code of the substitution node with expression `e`. -/
private def subst (S : SliceSpine) (e : SubstExpr) : Code :=
  ([(.const false, []), (.const true, [])],
    (List.range S.traceWidth).map fun i => dagSubstWire S.probeWidth (e.eval i))

/-- The code of the public clock checked against the substitution `e`, beside the writer's clock
and the proposed reads. -/
private def clock (S : SliceSpine) (e : SubstExpr) : Code :=
  let checked := Circuit.compCode S.outputs
    (Circuit.compCode S.probeWidth S.trace (S.subst e)) ([], S.pins)
  let main := Circuit.compCode S.x
    (Circuit.appendCode S.outputs ([], List.range S.outputs) checked) S.orig
  let left := Circuit.compCode (S.x + S.y) main ([], List.range S.x)
  let both := Circuit.compCode S.inputs (Circuit.appendCode (S.x + S.y) left S.writer)
    ([], List.range (S.x + S.y))
  Circuit.appendCode S.inputs both ([], S.reads)

/-- The code of the root with substitution `e`. -/
private def code (S : SliceSpine) (e : SubstExpr) : Code :=
  Circuit.compCode S.inputs S.check (S.clock e)

/-- Where a wire of `orig` lands in the root. -/
private def shift (S : SliceSpine) (i : ℕ) : ℕ :=
  Circuit.compCodeWire S.inputs (([], List.range (S.x + S.y)) : Code)
    (Circuit.compCodeWire (S.x + S.y) (([], List.range S.x) : Code) i)

/-- Where a wire of `trace` lands in the root, with substitution `e`. -/
private def mapWire (S : SliceSpine) (e : SubstExpr) (i : ℕ) : ℕ :=
  S.shift (Circuit.compCodeWire S.x S.orig
    (Circuit.compCodeWire S.outputs (([], S.pins) : Code)
      (Circuit.compCodeWire S.probeWidth (S.subst e) i)))

/-- The gates of the root after those of `trace`. -/
private def tailGates (S : SliceSpine) (e : SubstExpr) : List (Circuits.Boolean.Op × List ℕ) :=
  S.writer.1.map (dagRelabel
    (Circuit.compCodeWire S.inputs (([], List.range (S.x + S.y)) : Code) ∘
      Circuit.shiftCodeWire (S.x + S.y) (S.orig.1.length + (2 + S.trace.1.length)))) ++
    S.check.1.map (dagRelabel (Circuit.compCodeWire S.inputs (S.clock e)))

private theorem subst_wire (S : SliceSpine) (e : SubstExpr) (i : ℕ) :
    Circuit.compCodeWire S.probeWidth (S.subst e) i =
      if i < S.traceWidth then dagSubstWire S.probeWidth (e.eval i)
      else S.probeWidth + 2 + (i - S.traceWidth) := by
  by_cases h : i < S.traceWidth
  · simp [Circuit.compCodeWire, subst, h, List.getD_eq_getElem?_getD]
  · simp [Circuit.compCodeWire, subst, h]

/-- If every output of `trace` is a gate wire, the substitution does not change where the inputs
of `check` come from. -/
private theorem clock_wire_eq (S : SliceSpine) (e f : SubstExpr)
    (h : ∀ i ∈ S.trace.2, S.traceWidth ≤ i) :
    Circuit.compCodeWire S.inputs (S.clock e) = Circuit.compCodeWire S.inputs (S.clock f) := by
  have hout :
      S.trace.2.map (Circuit.compCodeWire S.probeWidth (S.subst e)) =
      S.trace.2.map (Circuit.compCodeWire S.probeWidth (S.subst f)) := by
    refine List.map_congr_left fun i hi => ?_
    simp only [S.subst_wire, not_lt.mpr (h i hi), ↓reduceIte]
  have hlen : (S.clock e).1.length = (S.clock f).1.length := by
    simp only [clock, Circuit.appendCode, Circuit.compCode, List.length_append, List.length_map]
    rfl
  have houtputs : (S.clock e).2 = (S.clock f).2 := by
    simp only [clock, Circuit.appendCode, Circuit.compCode, List.length_append, List.length_map,
      hout]
    rfl
  funext i
  simp only [Circuit.compCodeWire, hlen, houtputs]

private theorem gates (S : SliceSpine) (e : SubstExpr) :
    (S.code e).1 = S.orig.1.map (dagRelabel S.shift) ++
      [(.const false, []), (.const true, [])] ++
      S.trace.1.map (dagRelabel (S.mapWire e)) ++ S.tailGates e := by
  have hcomp (f g : ℕ → ℕ) (l : List (Circuits.Boolean.Op × List ℕ)) :
      (l.map (dagRelabel g)).map (dagRelabel f) = l.map (dagRelabel (f ∘ g)) := by
    rw [List.map_map]; exact List.map_congr_left fun a _ => by cases a; simp [dagRelabel]
  rw [code, Circuit.compCode]
  simp only [clock, subst, Circuit.appendCode, Circuit.compCode, List.length_append,
    List.length_map, List.length_cons, List.length_nil, List.map_nil, List.nil_append,
    List.append_nil, Nat.zero_add, Circuit.shiftCodeWire_zero, List.map_id, List.map_append,
    List.append_assoc, tailGates, show ∀ (f : ℕ → ℕ) (l : List (Circuits.Boolean.Op × List ℕ)),
      l.map (fun g => (g.1, g.2.map f)) = l.map (dagRelabel f) from fun _ _ => rfl, hcomp,
    show ∀ (f : ℕ → ℕ), ([(.const false, []), (.const true, [])] :
      List (Circuits.Boolean.Op × List ℕ)).map (dagRelabel f) =
        [(.const false, []), (.const true, [])] from fun _ => rfl,
    show ∀ (l : List (Circuits.Boolean.Op × List ℕ)), l.map (fun g => (g.1, g.2)) = l from
      fun _ => by simp]
  rfl

private theorem args (S : SliceSpine) (e : SubstExpr) :
    argWires (S.code e) = (argWires S.orig).map S.shift ++
      (argWires S.trace).map (S.mapWire e) ++ argWires (S.tailGates e, []) := by
  rw [show argWires (S.code e) = argWires ((S.code e).1, []) from rfl, S.gates,
    argWires_append_fst, argWires_append_fst, argWires_append_fst,
    argWires_map_dagRelabel, argWires_map_dagRelabel]
  rw [show argWires ([(.const false, []), (.const true, [])], []) = [] from rfl, List.append_nil]
  rfl

/-- Two substitutions give the same gate at position `g` of the root if they agree on every wire
below `traceWidth` that the gate of `trace` there reads, when `g` falls in `trace`. -/
private theorem code_getElem?_eq (S : SliceSpine) (e f : SubstExpr)
    (hout : ∀ i ∈ S.trace.2, S.traceWidth ≤ i) (g : ℕ)
    (h : ∀ op args, S.orig.1.length + 2 ≤ g →
      S.trace.1[g - (S.orig.1.length + 2)]? = some (op, args) →
      ∀ u ∈ args, u < S.traceWidth → e.eval u = f.eval u) :
    (S.code e).1[g]? = (S.code f).1[g]? := by
  have htail : S.tailGates e = S.tailGates f := by
    rw [tailGates, tailGates, S.clock_wire_eq e f hout]
  rw [S.gates, S.gates, htail]
  simp only [List.getElem?_append, List.length_append, List.length_map, List.length_cons,
    List.length_nil]
  split_ifs with h₁ h₂ h₃ <;> try rfl
  rw [List.getElem?_map, List.getElem?_map]
  rcases hx : S.trace.1[g - (S.orig.1.length + 2)]? with _ | ⟨op, args⟩
  · rfl
  simp only [Option.map_some, Option.some.injEq, dagRelabel, Prod.map_apply, Prod.mk.injEq,
    true_and]
  refine List.map_congr_left fun u hu => ?_
  unfold mapWire
  rw [S.subst_wire, S.subst_wire]
  split_ifs with hu'
  · rw [h op args (by omega) hx u hu hu']
  · rfl

/-- A wire of `trace` that the substitution `e` sends to the constant `c` lands on one of the two
constant gates of the root. -/
private theorem mapWire_inr (S : SliceSpine) (hp : S.pins.length = S.probeWidth)
    (ho : S.orig.2.length = S.outputs) (e : SubstExpr) {i : ℕ} {c : Bool}
    (hi : i < S.traceWidth) (he : e.eval i = .inr c) :
    S.mapWire e i = S.inputs + S.orig.1.length + if c then 1 else 0 := by
  simp only [mapWire, S.subst_wire, hi, ↓reduceIte, he, dagSubstWire, Sum.elim_inr]
  simp only [shift, Circuit.compCodeWire, hp, ho, List.length_nil, List.length_range]
  split_ifs <;> omega

/-- Two substitutions send a wire of `trace` to the same wire of the root if they agree on it, when
it is below `traceWidth`. -/
private theorem mapWire_congr (S : SliceSpine) {e f : SubstExpr} {i : ℕ}
    (h : i < S.traceWidth → e.eval i = f.eval i) : S.mapWire e i = S.mapWire f i := by
  unfold mapWire
  rw [S.subst_wire, S.subst_wire]
  split <;> simp_all only

/-- The wires that the consumers of the root read, its argument wires and then its outputs: those
of `orig`, then those of `trace` relabelled through the substitution, then the rest. -/
private theorem consumers_getElem? (S : SliceSpine) (e : SubstExpr) (j : ℕ) :
    (argWires (S.code e) ++ (S.code e).2)[j]? =
      if j < (argWires S.orig).length then ((argWires S.orig).map S.shift)[j]?
      else if j - (argWires S.orig).length < (argWires S.trace).length then
        ((argWires S.trace)[j - (argWires S.orig).length]?).map (S.mapWire e)
      else (argWires (S.tailGates e, []) ++ (S.code e).2)[j - (argWires S.orig).length -
        (argWires S.trace).length]? := by
  rw [S.args, List.append_assoc, List.append_assoc, List.getElem?_append, List.length_map,
    List.getElem?_append, List.length_map]
  simp only [List.getElem?_map]

/-- Argument slot `i` of `trace` is consumer wire `(argWires orig).length + i` of the root. -/
private theorem consumers_getElem?_add (S : SliceSpine) (e : SubstExpr) {i : ℕ}
    (hi : i < (argWires S.trace).length) :
    (argWires (S.code e) ++ (S.code e).2)[(argWires S.orig).length + i]? =
      ((argWires S.trace)[i]?).map (S.mapWire e) := by
  simp only [S.consumers_getElem?, Nat.add_sub_cancel_left, hi, ↓reduceIte,
    show ¬(argWires S.orig).length + i < (argWires S.orig).length by omega]

/-- If every output of `trace` is a gate wire, two substitutions give the root the same gates after
`trace`, the same outputs and the same argument slots. -/
private theorem tail_eq (S : SliceSpine) (e f : SubstExpr)
    (h : ∀ i ∈ S.trace.2, S.traceWidth ≤ i) :
    S.tailGates e = S.tailGates f ∧ (S.code e).2 = (S.code f).2 ∧
      Circuit.argSlots (S.code e).1 = Circuit.argSlots (S.code f).1 := by
  have hclk := S.clock_wire_eq e f h
  have htail : S.tailGates e = S.tailGates f := by rw [tailGates, tailGates, hclk]
  refine ⟨htail, by rw [code, code, Circuit.compCode, Circuit.compCode, hclk], ?_⟩
  have hlen (g : SubstExpr) :
      ∀ x ∈ S.trace.1, (dagRelabel (S.mapWire g) x).2.length = x.2.length := by
    simp [dagRelabel]
  simp only [S.gates, htail, Circuit.argSlots_append, Circuit.argSlots_map _ _ (hlen e),
    Circuit.argSlots_map _ _ (hlen f), List.length_append, List.length_map]

/-- If every output of `trace` is a gate wire, the consumer wires of the root under two
substitutions differ only in the block of `trace`, at a wire of `trace` below `traceWidth` on which
the substitutions differ. -/
private theorem consumers_ne (S : SliceSpine) {e f : SubstExpr}
    (hout : ∀ i ∈ S.trace.2, S.traceWidth ≤ i) {j : ℕ}
    (hne : (argWires (S.code e) ++ (S.code e).2)[j]? ≠ (argWires (S.code f) ++ (S.code f).2)[j]?) :
    (argWires S.orig).length ≤ j ∧ ∃ u, (argWires S.trace)[j - (argWires S.orig).length]? = some u ∧
      u < S.traceWidth ∧ e.eval u ≠ f.eval u ∧
      (argWires (S.code e) ++ (S.code e).2)[j]? = some (S.mapWire e u) ∧
      (argWires (S.code f) ++ (S.code f).2)[j]? = some (S.mapWire f u) := by
  obtain ⟨htail, houtEq, -⟩ := S.tail_eq e f hout
  rw [S.consumers_getElem?, S.consumers_getElem?, htail, houtEq] at hne ⊢
  split_ifs at hne ⊢ with h₁ h₂
  · exact absurd rfl hne
  · rcases hx : (argWires S.trace)[j - (argWires S.orig).length]? with _ | u
    · simp only [hx, Option.map_none, ne_eq, not_true_eq_false] at hne
    simp only [hx, Option.map_some, ne_eq, Option.some.injEq] at hne ⊢
    have hu : u < S.traceWidth := by_contra fun h => hne (S.mapWire_congr fun h' => absurd h' h)
    exact ⟨by omega, u, rfl, hu, fun h => hne (S.mapWire_congr fun _ => h), rfl, rfl⟩
  · exact absurd rfl hne

end SliceSpine

section AugmentedDag

variable (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
  (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
  (family : PublicControl.Family) (alu : ExactArithmetic.Family)
  {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (pc : ℕ) (dst : Fin 23)

/-- The codes of `augmentedDagSlice` that do not depend on the slice. -/
private def sliceSpine (hfit : WriterFits r (w + 1) n t) (adviceLen : ℕ) : SliceSpine :=
  let W := w + 1
  let kOrig := busWidth r W pc t
  let u := writerTicks W n t
  let kWriter := busWidth 40 W 0 u
  let x := PublicClock.clockWidth (OutputBuses.rowWidth r kOrig) (W + 1) t
  let y := PublicClock.clockWidth (OutputBuses.rowWidth 40 kWriter) (W + 1) u
  let o := t * ((r + 2) * 1) + t * EventOutput.outputWidth W + 1
  let c := u * ((40 + 2) * 1)
  let v := c + u * EventOutput.outputWidth W
  let nReads := Jobs.Writer.StreamPipeline.bitCount W n t
  let outW := (o + v) + nReads
  let d := Nat.clog 2 (adviceLen + t)
  let wChk := Jobs.augmentedWriterCheck (W + 1) w (t * 3) u nReads []
    (writerSource r W t hfit.writerInput_le) (writerReadAddress r W n t hfit)
  { x, y
    inputs := (x + y) + nReads
    outputs := t * ((r + 2) * 1) + t * EventOutput.outputWidth W
    probeWidth := t * (((W + 1) + W) + 1)
    traceWidth := arity d * (((W + 1) + d) + (((W + 1) + (W + W)) + 1))
    orig := (EventOutput.circuitry emit addr sel cmp family alu W kOrig t
      (PublicBuses.word_le_busWidth r W pc t) p).code
    pins := (Circuit.wiring signature (EventOutput.probePins (t * ((r + 2) * 1)) t W)).code.2
    trace := (Probe.traceCheck d (W + 1) W).code
    writer := ((writerClock emit addr sel cmp family alu W n t dst).comp
      (Circuit.wiring signature (Fin.natAdd x : Fin y → Fin (x + y)))).code
    reads := (Circuit.wiring signature
      (Fin.natAdd (x + y) : Fin nReads → Fin ((x + y) + nReads))).code.2
    check := ((Circuit.id signature outW).append
      (wChk.comp (Circuit.wiring signature
        (EventOutput.writerInputs (t * 3) o c u w nReads (writerSourceIndex r W t))))).code }

/-- The root of `augmentedDagSlice` has the code of `sliceSpine` with the substitution of the
slice. -/
private theorem augmentedDagSlice_code_root (hfit : WriterFits r (w + 1) n t)
    {adviceLen base : ℕ} {addrs vals : List ℕ}
    {D : Dag WireExpr SubstExpr AugFamily}
    (hDeq : augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
      adviceLen base addrs vals = D) :
    D.code D.root = (sliceSpine emit addr sel cmp family alu w n t p pc dst hfit adviceLen).code
      (DagWires.adviceSubstSliceExpr (w + 1 + 1) (w + 1) adviceLen t base addrs vals) := by
  set S := sliceSpine emit addr sel cmp family alu w n t p pc dst hfit adviceLen
  have hsub := (augmentedDagSlice_sameExcept emit addr sel cmp family alu w n t p pc dst
    adviceLen base base addrs vals addrs vals).2.2.1
  rw [hDeq] at hsub
  have hsubst : (substituteCircuit (DagWires.adviceSubstSliceSources (w + 1 + 1) (w + 1)
      adviceLen t base addrs vals)).code =
      S.subst (DagWires.adviceSubstSliceExpr (w + 1 + 1) (w + 1) adviceLen t base addrs vals) := by
    rw [← (Dag.realizes_subst _ hsub (DagWires.eval_adviceSubstSliceExpr _ _ _ _ _ _ _)).code,
      D.code_of_getElem? hsub (by simp [DagNode.children])]
    simp [DagNode.eval, SliceSpine.subst, SubstExpr.subst_eq_eval, S, sliceSpine]
  have hR := (augmentedDagSlice_spec emit addr sel cmp family alu w n t p pc dst hfit
    adviceLen base addrs vals).2
  rw [hDeq] at hR
  rw [hR.code, EventOutput.attachWriter, Circuit.code_comp]
  rw [SliceSpine.code, SliceSpine.clock, ← hsubst]
  simp only [S, sliceSpine, Circuit.parallel, Circuit.code_comp, Circuit.code_append,
    Circuit.code_wiring_castAdd]
  simp only [Circuit.id, Circuit.code_wiring_id]
  rw [Circuit.compCode_range_left _ _ _ (by simp [Circuit.code_wiring])]
  rfl

/-- The memory checker of `augmentedDagSlice` starts with the gates of the traced sorter below the
advice check node. From depth one on, the sorter satisfies `Dag.SortLeafSpec`, and the other gates
and the outputs of the memory checker read only gate wires. The proof works in the valid state
right after the memory checker. -/
private theorem augmentedDagSlice_trace {adviceLen base : ℕ} {addrs vals : List ℕ}
    {D : Dag WireExpr SubstExpr AugFamily}
    (hDeq : augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
      adviceLen base addrs vals = D) :
    let W := w + 1
    let d := Nat.clog 2 (adviceLen + t)
    let width := arity d * (((W + 1) + d) + (((W + 1) + (W + W)) + 1))
    ∃ st rest, sortTraceOfAtc D (augmentedDagAdviceSubIdx t p + 12 + 39 * d) = some st ∧
      (Probe.traceCheck d (W + 1) W).code.1 = (D.code st).1 ++ rest ∧
      (1 ≤ d → SortLeafSpec D D.cache (((W + 1) + d) + (((W + 1) + (W + W)) + 1)) d st ∧
        (∀ g ∈ rest, ∀ u ∈ g.2, width ≤ u) ∧
        ∀ u ∈ (Probe.traceCheck d (W + 1) W).code.2, width ≤ u) := by
  obtain ⟨s₄, s₅, tc, hV, htc, hatc, hIn⟩ := augmentedDagSlice_traceCheck emit addr sel cmp
    family alu w n t p pc dst adviceLen base addrs vals
  dsimp only at hatc hIn ⊢
  rw [hDeq] at hatc hIn
  obtain ⟨-, hV₅, hHas, -⟩ := buildTraceCheck_spec hV (Nat.clog 2 (adviceLen + t)) (w + 1 + 1)
    (w + 1)
  rw [htc] at hV₅ hHas
  have hIn₅ : (s₄.buildTraceCheck (Nat.clog 2 (adviceLen + t)) (w + 1 + 1) (w + 1)).1.InDag
      (s₅.toDag 0) := by
    rw [htc]
    exact List.prefix_refl _
  obtain ⟨mid, srt, st, rest, h₁, h₂, h₃, hcode, hbound⟩ :=
    buildTraceCheck_sortGates hV₅.1 hV₅.2 hIn₅
  rw [htc] at h₁ hcode hbound
  have hReal := (toDag_realizes hHas 0).code
  have hst : st < (s₅.toDag 0).nodes.length := (compChild?_snd_lt hV₅.1 h₃).trans
    ((compChild?_snd_lt hV₅.1 h₂).trans ((compChild?_snd_lt hV₅.1 h₁).trans hHas.lt_length))
  have h₀ : compChild? D Prod.fst (augmentedDagAdviceSubIdx t p + 12 + 39 * Nat.clog 2
      (adviceLen + t)) = some tc := by rw [compChild?, hatc]
  have hST : sortTraceOfAtc D (augmentedDagAdviceSubIdx t p + 12 + 39 * Nat.clog 2
      (adviceLen + t)) = some st := by
    simp only [sortTraceOfAtc, h₀, compChild?_of_isPrefix (D₀ := s₅.toDag 0) hIn h₁,
      compChild?_of_isPrefix (D₀ := s₅.toDag 0) hIn h₂,
      compChild?_of_isPrefix (D₀ := s₅.toDag 0) hIn h₃, Option.bind_eq_bind, Option.bind_some]
  refine ⟨st, rest, hST, ?_, fun hd => ?_⟩
  · rw [← hReal, hcode, Dag.code_eq_of_isPrefix (D := s₅.toDag 0) hIn hst]
  obtain ⟨st', hST', hLeaf⟩ := augmentedDagSlice_sortLeafSpec emit addr sel cmp family alu
    w n t p pc dst hd hDeq
  obtain rfl := Option.some.inj (hST'.symm.trans hST)
  obtain ⟨hrest, hout⟩ := hbound hd
  exact ⟨hLeaf, hrest, hReal ▸ hout⟩

/-- **The public clock and the sorter fit in the root.** Let the writer fit, as
`augmentedDagSlice_spec` needs to describe the root. Node `augmentedDagAdviceSubIdx t p - 3` of
`augmentedDagSlice`, which realizes the event circuitry of the public clock
(`augmentedDagSlice_realizes_clock`), and the traced sorter below the advice check node
`augmentedDagAdviceSubIdx t p + 12 + 39 * d` together have at most as many gates and argument slots
as the root. -/
theorem augmentedDagSlice_clock_trace (hfit : WriterFits r (w + 1) n t)
    (adviceLen base : ℕ) (addrs vals : List ℕ) :
    let D := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen base addrs vals
    let orig := augmentedDagAdviceSubIdx t p - 3
    let K := D.cache
    ∀ st, sortTraceOfAtc D (augmentedDagAdviceSubIdx t p + 12 + 39 * Nat.clog 2 (adviceLen + t)) =
        some st →
      K.size orig + K.size st ≤ K.size D.root ∧ K.arity orig + K.arity st ≤ K.arity D.root := by
  dsimp only
  have hO := (augmentedDagSlice_realizes_clock emit addr sel cmp family alu w n t p pc dst
    adviceLen base addrs vals).code
  generalize hDeq : augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
    adviceLen base addrs vals = D at hO
  obtain ⟨st, rest, hST, hTrace, -⟩ := augmentedDagSlice_trace emit addr sel cmp family alu
    w n t p pc dst hDeq
  have hCode := augmentedDagSlice_code_root emit addr sel cmp family alu w n t p pc dst hfit hDeq
  set S := sliceSpine emit addr sel cmp family alu w n t p pc dst hfit adviceLen
  replace hO : D.code (augmentedDagAdviceSubIdx t p - 3) = S.orig := hO
  replace hTrace : S.trace.1 = (D.code st).1 ++ rest := hTrace
  intro i hi
  obtain rfl := Option.some.inj (hi.symm.trans hST)
  have hK := D.cache_valid
  have hArgs : argWires S.trace = argWires (D.code i) ++ argWires (rest, []) := by
    rw [show argWires S.trace = argWires (S.trace.1, []) from rfl, hTrace, argWires_append_fst]
    rfl
  constructor
  · rw [(hK (augmentedDagAdviceSubIdx t p - 3)).1, (hK i).1, (hK D.root).1, hCode,
      SliceSpine.gates, hO, hTrace]
    simp only [List.length_append, List.length_map]
    omega
  · rw [hK.arity_eq (augmentedDagAdviceSubIdx t p - 3), hK.arity_eq i, hK.arity_eq D.root, hCode,
      SliceSpine.args, hO, hArgs]
    simp only [List.length_append, List.length_map]
    omega

/-- Gate and argument windows select pairs of consecutive rows. Clipping the row interval to the
advice leaves every selected row either inside the slice or outside the advice. -/
private theorem covered_of_leaf {width Z adviceLen first last base len q o : ℕ}
    (hbase : base = min adviceLen (2 * first - Z))
    (hlen : len = min adviceLen (2 * last - Z) - base)
    (hl : first ≤ q) (hr : q < last)
    (ho₁ : 2 * q * width ≤ o) (ho₂ : o < (2 * q + 2) * width) :
    o / width < Z ∨ Z + adviceLen ≤ o / width ∨
      (base ≤ o / width - Z ∧ o / width - Z < base + len) := by
  stride_omega

/-- **Gate locality of advice slices.** Let the writer fit, as `augmentedDagSlice_spec` needs to
describe the root, and let `2 ≤ adviceLen + t`, so that the advice checker sorts at depth at least
one. For a window `[gLo, gLo + cnt)` of gates of the root, compute the advice rows
`adviceGateSliceRange` on the empty slice. Then at every gate `g` of the window, `Dag.gateDesc` at
the root of `augmentedDagSlice` on those rows of `addrsFull` and `valsFull` agrees with
`Dag.gateDesc` at the root of `augmentedDagSlice` on the whole lists. -/
theorem augmentedDagSlice_gateDesc_eq (hfit : WriterFits r (w + 1) n t)
    (adviceLen : ℕ) (hlen : 2 ≤ adviceLen + t) (addrsFull valsFull : List ℕ) {gLo cnt g : ℕ}
    (hg₁ : gLo ≤ g) (hg₂ : g < gLo + cnt) :
    let D₀ := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen 0 [] []
    let range := adviceGateSliceRange D₀ D₀.cache (augmentedDagAdviceSubIdx t p) adviceLen t gLo cnt
    let D₁ := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen range.1
      ((addrsFull.drop range.1).take range.2) ((valsFull.drop range.1).take range.2)
    let D₂ := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen 0
      addrsFull valsFull
    D₁.gateDesc D₁.cache D₁.nodes.length D₁.root g =
      D₂.gateDesc D₂.cache D₂.nodes.length D₂.root g := by
  intro D₀ range D₁ D₂
  have hEq₁ : augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen range.1
      ((addrsFull.drop range.1).take range.2) ((valsFull.drop range.1).take range.2) = D₁ := rfl
  have hEq₂ : augmentedDagSlice emit addr sel cmp family alu w n t p pc dst adviceLen 0
      addrsFull valsFull = D₂ := rfl
  set subIdx := augmentedDagAdviceSubIdx t p
  have hrangeEq : range = adviceGateSliceRange D₁ D₁.cache subIdx adviceLen t gLo cnt :=
    (augmentedDagSlice_adviceSliceRange_eq emit addr sel cmp family alu w n t p pc dst
      adviceLen 0 range.1 [] [] ((addrsFull.drop range.1).take range.2)
      ((valsFull.drop range.1).take range.2) subIdx gLo cnt).1
  clear_value D₁ D₂ range D₀
  obtain ⟨hD₁, -, hr₁, -⟩ := hEq₁ ▸ (augmentedDagSlice_spec emit addr sel cmp family alu w n t p
    pc dst hfit adviceLen range.1 ((addrsFull.drop range.1).take range.2)
    ((valsFull.drop range.1).take range.2)).1
  obtain ⟨hD₂, -, hr₂, -⟩ := hEq₂ ▸ (augmentedDagSlice_spec emit addr sel cmp family alu w n t p
    pc dst hfit adviceLen 0 addrsFull valsFull).1
  rw [gateDesc_eq hD₁ D₁.cache_valid _ _ hr₁, gateDesc_eq hD₂ D₂.cache_valid _ _ hr₂,
    augmentedDagSlice_code_root emit addr sel cmp family alu w n t p pc dst hfit hEq₁,
    augmentedDagSlice_code_root emit addr sel cmp family alu w n t p pc dst hfit hEq₂]
  obtain ⟨st, rest, hST, hTrace, hdep⟩ := augmentedDagSlice_trace emit addr sel cmp family alu
    w n t p pc dst hEq₁
  set d := Nat.clog 2 (adviceLen + t)
  obtain ⟨hLeaf, hrest, hout⟩ := hdep (Nat.clog_pos (by decide) hlen)
  set S := sliceSpine emit addr sel cmp family alu w n t p pc dst hfit adviceLen
  have hO : S.orig.1.length = D₁.cache.size (subIdx - 3) := by
    rw [(D₁.cache_valid _).1, ← hEq₁, (augmentedDagSlice_realizes_clock ..).code]
    rfl
  replace hTrace : S.trace.1 = (D₁.code st).1 ++ rest := hTrace
  refine S.code_getElem?_eq _ _ hout g fun op args hge hget u hu hlt => ?_
  rw [hTrace] at hget
  obtain ⟨j, hjdef⟩ : ∃ j, j = g - (S.orig.1.length + 2) := ⟨_, rfl⟩
  rw [← hjdef] at hget
  by_cases hj : j < (D₁.code st).1.length
  swap
  · rw [List.getElem?_append_right (by omega)] at hget
    exact absurd hlt (not_lt.mpr (hrest _ (List.mem_of_getElem? hget) u hu))
  rw [List.getElem?_append_left hj] at hget
  have hW := hLeaf.gate_wires j op args hget u hu (by simpa [S, sliceSpine] using hlt)
  have hjK : j < D₁.cache.size st := by rwa [(D₁.cache_valid st).1]
  obtain ⟨gLo', hgLo'⟩ : ∃ x, x = gLo - (D₁.cache.size (subIdx - 3) + 2) := ⟨_, rfl⟩
  obtain ⟨gHi', hgHi'⟩ : ∃ x, x = gLo + cnt - (D₁.cache.size (subIdx - 3) + 2) := ⟨_, rfl⟩
  have hqLo := (hLeaf.gates.lip (gLo' + 1) (j + 1) (by omega)).2
  have hqHi := (hLeaf.gates.lip (j + 1) gHi' (by omega)).2
  have hpos := hLeaf.gates.pos (j + 1) (by omega)
  have hrg : range = (min adviceLen (2 * (findLeafForGate D₁ D₁.cache d st (gLo' + 1) - 1) -
        (2 ^ d - (adviceLen + t))),
      min adviceLen (2 * findLeafForGate D₁ D₁.cache d st gHi' - (2 ^ d - (adviceLen + t))) -
        min adviceLen (2 * (findLeafForGate D₁ D₁.cache d st (gLo' + 1) - 1) -
          (2 ^ d - (adviceLen + t)))) := by
    rw [hrangeEq, hgLo', hgHi']
    unfold adviceGateSliceRange adviceSliceRange
    dsimp only
    rw [hST, Option.getD_some]
  exact DagWires.adviceSubstSliceExpr_eval_eq_of_covered
    (covered_of_leaf (congrArg Prod.fst hrg) (by rw [hrg]) (by omega) (by omega) hW.2.1 hW.2.2)

/-! ### Consumer wires and ports across slices -/

/-- The consumer wires, argument wires then outputs, at the roots of two slices `D₁` and `D₂` of
`augmentedDagSlice` with substitution expressions `e₁` and `e₂`. The argument slots of the sorter
`st` of `D₁` below the advice check node `atc` follow the `A` argument slots of the public clock,
leaf `q` of the sorter reads the inputs `[2 * q * RW, (2 * q + 2) * RW)`, and the substitution's
two constant gates are the wires `w0` and `w0 + 1`. -/
private structure SlotAgreement (D₁ D₂ : Dag WireExpr SubstExpr AugFamily) (atc A d RW : ℕ)
    (e₁ e₂ : SubstExpr) (st w0 : ℕ) : Prop where
  trace : sortTraceOfAtc D₁ atc = some st
  leaves : SortLeafSpec D₁ D₁.cache RW d st
  bound : A + D₁.cache.arity st ≤ D₁.cache.arity D₁.root
  outputs : (D₁.code D₁.root).2 = (D₂.code D₂.root).2
  slots : Circuit.argSlots (D₁.code D₁.root).1 = Circuit.argSlots (D₂.code D₂.root).1
  /-- The consumer wires differ only at argument slots of the sorter, in a leaf whose inputs the
  two substitutions treat differently, and only by constant gates. -/
  diff : ∀ j, (argWires (D₁.code D₁.root) ++ (D₁.code D₁.root).2)[j]? ≠
      (argWires (D₂.code D₂.root) ++ (D₂.code D₂.root).2)[j]? →
    let q := findLeafForArg D₁ D₁.cache d st (j - A + 1) - 1
    A ≤ j ∧ j - A < D₁.cache.arity st ∧
      (∃ o, 2 * q * RW ≤ o ∧ o < (2 * q + 2) * RW ∧ e₁.eval o ≠ e₂.eval o) ∧
      (∃ c : Bool, (argWires (D₁.code D₁.root) ++ (D₁.code D₁.root).2)[j]? =
        some (w0 + if c then 1 else 0)) ∧
      ∃ c : Bool, (argWires (D₂.code D₂.root) ++ (D₂.code D₂.root).2)[j]? =
        some (w0 + if c then 1 else 0)
  /-- Every leaf reads each constant gate at a common argument slot. -/
  hit : ∀ q < 2 ^ (d - 1), ∀ c : Bool, ∃ i < D₁.cache.arity st,
    findLeafForArg D₁ D₁.cache d st (i + 1) = q + 1 ∧
      (argWires (D₁.code D₁.root) ++ (D₁.code D₁.root).2)[A + i]? =
        some (w0 + if c then 1 else 0) ∧
      (argWires (D₂.code D₂.root) ++ (D₂.code D₂.root).2)[A + i]? =
        some (w0 + if c then 1 else 0)

/-- When `2 ≤ t`, the last comparator leaf of the advice checker's sorter reads no advice row, so
every slice of the advice gives its inputs the same values. -/
private theorem adviceSubstSliceExpr_eval_eq_of_last {W adviceLen t base₁ base₂ o : ℕ}
    {addrs₁ vals₁ addrs₂ vals₂ : List ℕ} (ht : 2 ≤ t)
    (ho : 2 * (2 ^ (Nat.clog 2 (adviceLen + t) - 1) - 1) *
      (((W + 1) + Nat.clog 2 (adviceLen + t)) + (((W + 1) + (W + W)) + 1)) ≤ o) :
    (DagWires.adviceSubstSliceExpr (W + 1) W adviceLen t base₁ addrs₁ vals₁).eval o =
      (DagWires.adviceSubstSliceExpr (W + 1) W adviceLen t base₂ addrs₂ vals₂).eval o := by
  refine DagWires.adviceSubstSliceExpr_eval_eq_of_not_advice_row (Or.inr ?_)
  have hd : 1 ≤ Nat.clog 2 (adviceLen + t) := Nat.clog_pos (by decide) (by omega)
  have hrow := (Nat.le_div_iff_mul_le (by omega)).2 ho
  have hpow2 := mul_pow_sub_one (Nat.ne_of_gt hd) (2 : ℕ)
  have hclog : adviceLen + t ≤ 2 ^ Nat.clog 2 (adviceLen + t) := Nat.le_pow_clog (by decide) _
  omega

/-- Any two slices of `augmentedDagSlice` of the same length satisfy `SlotAgreement`, when the
writer fits and `2 ≤ adviceLen + t`, so that the checker sorts at depth at least one. -/
private theorem augmentedDagSlice_slotAgreement (hfit : WriterFits r (w + 1) n t)
    {adviceLen base₁ base₂ : ℕ} (hadv : 2 ≤ adviceLen + t) {addrs₁ vals₁ addrs₂ vals₂ : List ℕ}
    {D₁ D₂ : Dag WireExpr SubstExpr AugFamily}
    (hD₁ : augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
      adviceLen base₁ addrs₁ vals₁ = D₁)
    (hD₂ : augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
      adviceLen base₂ addrs₂ vals₂ = D₂) :
    let W := w + 1
    let d := Nat.clog 2 (adviceLen + t)
    ∃ st w0, SlotAgreement D₁ D₂ (augmentedDagAdviceSubIdx t p + 12 + 39 * d)
      (D₁.cache.arity (augmentedDagAdviceSubIdx t p - 3)) d
      (((W + 1) + d) + (((W + 1) + (W + W)) + 1))
      (DagWires.adviceSubstSliceExpr (W + 1) W adviceLen t base₁ addrs₁ vals₁)
      (DagWires.adviceSubstSliceExpr (W + 1) W adviceLen t base₂ addrs₂ vals₂) st w0 := by
  intro W d
  have hd : 1 ≤ d := Nat.clog_pos (by decide) (by omega)
  obtain ⟨st, rest, hST, hTrace, hdep⟩ := augmentedDagSlice_trace emit addr sel cmp family alu
    w n t p pc dst hD₁
  obtain ⟨hLeaf, hrest, hout⟩ := hdep hd
  have hC₁ := augmentedDagSlice_code_root emit addr sel cmp family alu w n t p pc dst hfit hD₁
  have hC₂ := augmentedDagSlice_code_root emit addr sel cmp family alu w n t p pc dst hfit hD₂
  set S := sliceSpine emit addr sel cmp family alu w n t p pc dst hfit adviceLen
  set e₁ := DagWires.adviceSubstSliceExpr (W + 1) W adviceLen t base₁ addrs₁ vals₁
  set e₂ := DagWires.adviceSubstSliceExpr (W + 1) W adviceLen t base₂ addrs₂ vals₂
  have hO : D₁.code (augmentedDagAdviceSubIdx t p - 3) = S.orig := hD₁ ▸
    (augmentedDagSlice_realizes_clock emit addr sel cmp family alu w n t p pc dst adviceLen base₁
      addrs₁ vals₁).code
  replace hTrace : S.trace.1 = (D₁.code st).1 ++ rest := hTrace
  have hK := D₁.cache_valid
  have hA : D₁.cache.arity (augmentedDagAdviceSubIdx t p - 3) = (argWires S.orig).length := by
    rw [hK.arity_eq, hO]
  have hX : argWires S.trace = argWires (D₁.code st) ++ argWires (rest, []) := by
    rw [show argWires S.trace = argWires (S.trace.1, []) from rfl, hTrace, argWires_append_fst]
    rfl
  obtain ⟨htail, houtEq, hslots⟩ := S.tail_eq e₁ e₂ hout
  have hp : S.pins.length = S.probeWidth := by
    simp [S, sliceSpine, Circuit.code_wiring, EventOutput.probeWidth]
  have ho : S.orig.2.length = S.outputs := by simp [S, sliceSpine, Circuit.code]
  refine ⟨st, S.inputs + S.orig.1.length, ⟨hST, hLeaf, ?_, by rw [hC₁, hC₂, houtEq],
    by rw [hC₁, hC₂, hslots], fun j hne => ?_, fun q hq c => ?_⟩⟩
  · rw [hK.arity_eq D₁.root, hC₁, SliceSpine.args, hA, hK.arity_eq st]
    simp only [List.length_append, List.length_map, hX]
    omega
  · rw [hC₁, hC₂] at hne ⊢
    obtain ⟨hjA, u, hx, hu, heval, hv₁, hv₂⟩ := S.consumers_ne hout hne
    have hjst : j - (argWires S.orig).length < (argWires (D₁.code st)).length := by
      by_contra hge
      rw [hX, List.getElem?_append_right (by omega)] at hx
      obtain ⟨g, hg, hug⟩ := List.mem_flatMap.mp (List.mem_of_getElem? hx)
      exact absurd (hrest g hg u hug) (not_le.mpr hu)
    have hW := hLeaf.arg_wires _ u (by rwa [hX, List.getElem?_append_left hjst] at hx)
      (by simpa [S, sliceSpine, BitonicSort.arity_eq_two_pow] using hu)
    obtain ⟨⟨c₁, hc₁⟩, c₂, hc₂⟩ := DagWires.adviceSubstSliceExpr_eval_diff_inr heval
    rw [hA, hv₁, hv₂, S.mapWire_inr hp ho e₁ hu hc₁, S.mapWire_inr hp ho e₂ hu hc₂]
    exact ⟨hjA, by rwa [hK.arity_eq st], ⟨u, hW.2.1, hW.2.2, heval⟩, ⟨c₁, rfl⟩, c₂, rfl⟩
  · obtain ⟨u, hu₁, hu₂, hev⟩ :=
      DagWires.exists_adviceSubstSliceExpr_eval_eq_inr (a := W + 1) (w := W) hd c q
    have hu : u < S.traceWidth :=
      hu₂.trans_le (Nat.mul_le_mul_right _ (BitonicSort.two_mul_add_two_le_arity hd hq))
    obtain ⟨i, hi, hiu, hleaf⟩ := hLeaf.leaf_hit q hq u hu₁ hu₂
    have hXi : (argWires S.trace)[i]? = some u := by
      rw [hX, List.getElem?_append_left (by rwa [← hK.arity_eq st]), hiu]
    have hiX := (List.getElem?_eq_some_iff.mp hXi).1
    refine ⟨i, hi, hleaf, ?_, ?_⟩ <;> rw [hA]
    · rw [hC₁, S.consumers_getElem?_add e₁ hiX, hXi, Option.map_some,
        S.mapWire_inr hp ho e₁ hu (hev _ _ _)]
    · rw [hC₂, S.consumers_getElem?_add e₂ hiX, hXi, Option.map_some,
        S.mapWire_inr hp ho e₂ hu (hev _ _ _)]

/-- Before a cutoff `k`, the searches for a wire among the consumer wires of the two roots agree if
some leaf `q₀` has, for every slot before `k` where the consumer wires differ, its argument slots
of the sorter at or after that slot and before `k`. -/
private theorem SlotAgreement.prev_eq {D₁ D₂ : Dag WireExpr SubstExpr AugFamily}
    {atc A d RW st w0 q₀ k : ℕ} {e₁ e₂ : SubstExpr}
    (h : SlotAgreement D₁ D₂ atc A d RW e₁ e₂ st w0) (hq₀ : q₀ < 2 ^ (d - 1))
    (hk : ∀ j < k, (argWires (D₁.code D₁.root) ++ (D₁.code D₁.root).2)[j]? ≠
        (argWires (D₂.code D₂.root) ++ (D₂.code D₂.root).2)[j]? → ∀ i < D₁.cache.arity st,
      findLeafForArg D₁ D₁.cache d st (i + 1) = q₀ + 1 → j ≤ A + i ∧ A + i < k)
    (wire : ℕ) :
    listPrevIdx? (argWires (D₁.code D₁.root) ++ (D₁.code D₁.root).2) (· == wire) k =
      listPrevIdx? (argWires (D₂.code D₂.root) ++ (D₂.code D₂.root).2) (· == wire) k := by
  refine listPrevIdx?_eq_of_forall_ne_hit fun j hj hne ⟨x, hx, hP⟩ => ?_
  obtain ⟨-, -, -, ⟨c₁, h₁⟩, c₂, h₂⟩ := h.diff j hne
  obtain ⟨c, rfl⟩ : ∃ c : Bool, x = w0 + if c then 1 else 0 := by
    rcases hx with hx | hx
    · exact ⟨c₁, Option.some.inj (hx.symm.trans h₁)⟩
    · exact ⟨c₂, Option.some.inj (hx.symm.trans h₂)⟩
  obtain ⟨i, hi, hleaf, hx₁, hx₂⟩ := h.hit q₀ hq₀ c
  obtain ⟨hji, hik⟩ := hk j hj hne i hi hleaf
  exact ⟨A + i, hji, hik, _, hx₁, hx₂, hP⟩

/-- From the end of the argument slots of the sorter on, the searches for a wire among the
consumer wires of the two roots agree when the two substitutions agree on the inputs of the last
leaf: the last leaf then reads both constant gates after every slot where the consumer wires
differ. -/
private theorem SlotAgreement.prev_eq_of_le {D₁ D₂ : Dag WireExpr SubstExpr AugFamily}
    {atc A d RW st w0 k : ℕ} {e₁ e₂ : SubstExpr}
    (h : SlotAgreement D₁ D₂ atc A d RW e₁ e₂ st w0)
    (hlast : ∀ o, 2 * (2 ^ (d - 1) - 1) * RW ≤ o → e₁.eval o = e₂.eval o)
    (hk : A + D₁.cache.arity st ≤ k) (wire : ℕ) :
    listPrevIdx? (argWires (D₁.code D₁.root) ++ (D₁.code D₁.root).2) (· == wire) k =
      listPrevIdx? (argWires (D₂.code D₂.root) ++ (D₂.code D₂.root).2) (· == wire) k := by
  have hpow := Nat.two_pow_pos (d - 1)
  refine h.prev_eq (q₀ := 2 ^ (d - 1) - 1) (by omega) (fun j _ hne i hi hleaf => ?_) wire
  obtain ⟨hjA, -, ⟨o, ho, -, hne'⟩, -⟩ := h.diff j hne
  have hcap : findLeafForArg D₁ D₁.cache d st (j - A + 1) ≤ 2 ^ (d - 1) :=
    countSortLeaves_le _ _ d st _
  have hlt : findLeafForArg D₁ D₁.cache d st (j - A + 1) < 2 ^ (d - 1) :=
    hcap.lt_of_ne fun heq => hne' (hlast o (by rwa [heq] at ho))
  refine ⟨le_of_not_gt fun hgt => ?_, by omega⟩
  have := (h.leaves.args.lip (i + 1) (j - A + 1) (by omega)).2
  omega

/-- With a budget of at least three and a step budget `rem` of at least `augRemBound`, the search of
`Dag.prevConsumerWith` at the root of a slice of `augmentedDagSlice` does not answer `unknown`. -/
private theorem prevConsumerWith_ne_unknown_of_slice (hr : 0 < r) (ht : 0 < t)
    (hfit : WriterFits r (w + 1) n t) {adviceLen base : ℕ} {addrs vals : List ℕ}
    (hadv : 2 ≤ adviceLen + t) {budget rem : ℕ} (hbg : 3 ≤ budget)
    (hrem : augRemBound
      (ClockLeaves.ofFamilies emit addr sel cmp family alu (w + 1) (busWidth r (w + 1) pc t) p)
      (ClockLeaves.ofFamilies emit addr sel cmp family alu (w + 1)
        (busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t)) (writerInstructions dst))
      r w n t pc adviceLen ≤ rem)
    {D : Dag WireExpr SubstExpr AugFamily}
    (hD : augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
      adviceLen base addrs vals = D) (wire k : ℕ) :
    (D.prevConsumerWith D.cache D.allGates budget rem D.root wire k).1 ≠ .unknown := by
  have hV := hD ▸ (augmentedDagSlice_spec emit addr sel cmp family alu w n t p pc dst hfit
    adviceLen base addrs vals).1
  obtain ⟨hP, hA⟩ := buildAugmentedGraphRaw_outPreBound_argPrevOk hV.1 hV.2.1 D.cache_valid hbg
    hr ht hadv hfit hD.symm
  exact prevConsumerWith_ne_unknown
    (Option.isSome_iff_exists.2 ((hP _ wire hV.2.2.1 le_rfl).imp fun _ h => h.1))
    (fun k' _ => (hA _ rem wire k' hV.2.2.1 le_rfl hrem).1)

/-- Under the hypotheses of `prevConsumerWith_ne_unknown_of_slice`, `Dag.upstreamWith` at the root
of a slice of `augmentedDagSlice` answers with the port of the last earlier consumer of the wire, or
with the wire's source port if there is none. -/
private theorem upstreamWith_eq_listPrevIdx (hr : 0 < r) (ht : 0 < t)
    (hfit : WriterFits r (w + 1) n t) {adviceLen base : ℕ} {addrs vals : List ℕ}
    (hadv : 2 ≤ adviceLen + t) {budget rem : ℕ} (hbg : 3 ≤ budget)
    (hrem : augRemBound
      (ClockLeaves.ofFamilies emit addr sel cmp family alu (w + 1) (busWidth r (w + 1) pc t) p)
      (ClockLeaves.ofFamilies emit addr sel cmp family alu (w + 1)
        (busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t)) (writerInstructions dst))
      r w n t pc adviceLen ≤ rem)
    {D : Dag WireExpr SubstExpr AugFamily}
    (hD : augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
      adviceLen base addrs vals = D) (wireCount wire k : ℕ) :
    (D.upstreamWith D.cache D.allGates budget rem D.root wireCount wire k).1 =
      some (match listPrevIdx? (argWires (D.code D.root) ++ (D.code D.root).2) (· == wire) k with
        | some j => 3 * (wireCount + j) + 2
        | none => 3 * wire + 2) := by
  have hV := hD ▸ (augmentedDagSlice_spec emit addr sel cmp family alu w n t p pc dst hfit
    adviceLen base addrs vals).1
  exact upstreamWith_fst_eq hV.1 hV.2.1 D.cache_valid (prevConsumerWith_ne_unknown_of_slice emit
    addr sel cmp family alu w n t p pc dst hr ht hfit hadv hbg hrem hD wire k)

/-- **Terminal ports agree across slices.** Let `r` be positive, `2 ≤ t` and the writer fit, and let
the budget be at least three and the step budget `rem` at least `augRemBound`. Then on any two
slices of the advice of the same length, `Dag.terminalPortWith` at the root of
`augmentedDagSlice` gives the same port for every wire. -/
private theorem augmentedDagSlice_terminalPortWith_eq (hr : 0 < r) (ht : 2 ≤ t)
    (hfit : WriterFits r (w + 1) n t) (adviceLen base₁ base₂ : ℕ)
    (addrs₁ vals₁ addrs₂ vals₂ : List ℕ) {budget rem wireCount wire : ℕ} (hbg : 3 ≤ budget)
    (hrem : augRemBound
      (ClockLeaves.ofFamilies emit addr sel cmp family alu (w + 1) (busWidth r (w + 1) pc t) p)
      (ClockLeaves.ofFamilies emit addr sel cmp family alu (w + 1)
        (busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t)) (writerInstructions dst))
      r w n t pc adviceLen ≤ rem) :
    let D₁ := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
      adviceLen base₁ addrs₁ vals₁
    let D₂ := augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
      adviceLen base₂ addrs₂ vals₂
    (D₁.terminalPortWith D₁.cache D₁.allGates budget rem D₁.root wireCount wire).1 =
      (D₂.terminalPortWith D₂.cache D₂.allGates budget rem D₂.root wireCount wire).1 := by
  have hC := augmentedDagSlice_cache_eq emit addr sel cmp family alu w n t p pc dst
    adviceLen base₁ base₂ addrs₁ vals₁ addrs₂ vals₂
  dsimp only at hC ⊢
  generalize hD₁ : augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
    adviceLen base₁ addrs₁ vals₁ = D₁ at hC
  generalize hD₂ : augmentedDagSlice emit addr sel cmp family alu w n t p pc dst
    adviceLen base₂ addrs₂ vals₂ = D₂ at hC
  obtain ⟨st, w0, h⟩ := augmentedDagSlice_slotAgreement emit addr sel cmp family alu w n t p pc
    dst hfit (by omega) hD₁ hD₂
  have hk : D₂.cache.arity D₂.root + D₂.cache.outputCount D₂.root =
      D₁.cache.arity D₁.root + D₁.cache.outputCount D₁.root := by
    rw [hC.1, hC.2]
  unfold terminalPortWith
  rw [hk, upstreamWith_eq_listPrevIdx emit addr sel cmp family alu w n t p pc dst hr (by omega)
    hfit (by omega) hbg hrem hD₁, upstreamWith_eq_listPrevIdx emit addr sel cmp family alu w n t p
    pc dst hr (by omega) hfit (by omega) hbg hrem hD₂,
    h.prev_eq_of_le (fun _ ho => adviceSubstSliceExpr_eval_eq_of_last ht ho)
      (h.bound.trans (Nat.le_add_right _ _))]

/-- On the slice that `adviceLinkSliceRange` computes for a window `[kLo, kLo + cnt)` of consumers,
the consumer wires of the root at every `k` of the window, and the searches before `k` for every
wire, agree with those on the whole advice. -/
private theorem SlotAgreement.window {D₁ D₂ : Dag WireExpr SubstExpr AugFamily}
    {W adviceLen t subIdx st w0 kLo cnt k : ℕ} {addrsFull valsFull : List ℕ}
    (h : SlotAgreement D₁ D₂ (subIdx + 12 + 39 * Nat.clog 2 (adviceLen + t))
      (D₁.cache.arity (subIdx - 3)) (Nat.clog 2 (adviceLen + t))
      (((W + 1) + Nat.clog 2 (adviceLen + t)) + (((W + 1) + (W + W)) + 1))
      (DagWires.adviceSubstSliceExpr (W + 1) W adviceLen t
        (adviceLinkSliceRange D₁ D₁.cache subIdx adviceLen t kLo cnt).1
        ((addrsFull.drop (adviceLinkSliceRange D₁ D₁.cache subIdx adviceLen t kLo cnt).1).take
          (adviceLinkSliceRange D₁ D₁.cache subIdx adviceLen t kLo cnt).2)
        ((valsFull.drop (adviceLinkSliceRange D₁ D₁.cache subIdx adviceLen t kLo cnt).1).take
          (adviceLinkSliceRange D₁ D₁.cache subIdx adviceLen t kLo cnt).2))
      (DagWires.adviceSubstSliceExpr (W + 1) W adviceLen t 0 addrsFull valsFull) st w0)
    (hk₁ : kLo ≤ k) (hk₂ : k < kLo + cnt) :
    (argWires (D₁.code D₁.root) ++ (D₁.code D₁.root).2)[k]? =
        (argWires (D₂.code D₂.root) ++ (D₂.code D₂.root).2)[k]? ∧
      ∀ wire, listPrevIdx? (argWires (D₁.code D₁.root) ++ (D₁.code D₁.root).2) (· == wire) k =
        listPrevIdx? (argWires (D₂.code D₂.root) ++ (D₂.code D₂.root).2) (· == wire) k := by
  set d := Nat.clog 2 (adviceLen + t)
  set A := D₁.cache.arity (subIdx - 3)
  have hL := h.leaves.args
  obtain ⟨qS, hqS⟩ : ∃ x, x = findLeafForArg D₁ D₁.cache d st (kLo - A + 1) - 2 := ⟨_, rfl⟩
  obtain ⟨qE, hqE⟩ : ∃ x, x = findLeafForArg D₁ D₁.cache d st (kLo + cnt - A) := ⟨_, rfl⟩
  have hrg : adviceLinkSliceRange D₁ D₁.cache subIdx adviceLen t kLo cnt =
      (min adviceLen (2 * qS - (2 ^ d - (adviceLen + t))),
        min adviceLen (2 * qE - (2 ^ d - (adviceLen + t))) -
          min adviceLen (2 * qS - (2 ^ d - (adviceLen + t)))) := by
    rw [hqS, hqE]
    unfold adviceLinkSliceRange adviceSliceRange
    dsimp only
    rw [h.trace, Option.getD_some]
  -- Every slot before the end of the window where the consumer wires differ lies in a leaf
  -- before `qS`: the rows of the later leaves up to the window are in the slice.
  have hbefore : ∀ j < kLo + cnt, (argWires (D₁.code D₁.root) ++ (D₁.code D₁.root).2)[j]? ≠
      (argWires (D₂.code D₂.root) ++ (D₂.code D₂.root).2)[j]? →
        findLeafForArg D₁ D₁.cache d st (j - A + 1) ≤ qS := by
    intro j hj hne
    obtain ⟨hjA, hjst, ⟨o, ho₁, ho₂, hne'⟩, -⟩ := h.diff j hne
    by_contra hlt
    have hpos := hL.pos (j - A + 1) (by omega)
    have hle := (hL.lip (j - A + 1) (kLo + cnt - A) (by omega)).2
    exact hne' (DagWires.adviceSubstSliceExpr_eval_eq_of_covered (covered_of_leaf
      (congrArg Prod.fst hrg) (by rw [hrg]) (by omega) (by omega) ho₁ ho₂))
  have hposk := hL.pos (k - A + 1) (by omega)
  refine ⟨by_contra fun hne => ?_, fun wire => ?_⟩
  · have := hbefore k hk₂ hne
    have := (hL.lip (kLo - A + 1) (k - A + 1) (by omega)).2
    omega
  have hmax : findLeafForArg D₁ D₁.cache d st (kLo - A + 1) ≤ 2 ^ (d - 1) :=
    countSortLeaves_le _ _ d st _
  have hpow := Nat.two_pow_pos (d - 1)
  refine h.prev_eq (q₀ := qS) (by omega) (fun j hj hne i _ hleaf => ?_) wire
  have hjq := hbefore j (by omega) hne
  obtain ⟨hjA, -⟩ := h.diff j hne
  have hpos := hL.pos (j - A + 1) (by omega)
  constructor
  · by_contra hbad
    have := (hL.lip (i + 1) (j - A + 1) (by omega)).2
    omega
  · by_contra hbad
    have := (hL.lip (kLo - A + 1) (i + 1) (by omega)).2
    omega

/-- **Terminal ports of advice slices.** Let `r` be positive, `2 ≤ t` and the writer fit, let the
budget be at least three and the step budget `rem` at least `augRemBound`, and let the layout `L`
count the consumers of `PublicCount.augmentedGraphCircuit` on registers `s` and the advice `advice`.
Then on any slice of the advice, `Dag.terminalPortWith` at the root of `augmentedDagSlice` gives
for every wire the port `PairSweep.upstream` of that circuit after all `L.count` consumers. -/
theorem augmentedDagSlice_terminalPortWith_eq_upstream (hr : 0 < r) (ht : 2 ≤ t)
    (hfit : WriterFits r (w + 1) n t) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1)))) {L : PairSweep.Layout}
    (hcount : L.count = (PairSweep.orderedConsumers
      (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst hfit)).length)
    (rest : ℕ → ℕ) (base : ℕ) (addrs vals : List ℕ) {budget rem wire : ℕ} (hbg : 3 ≤ budget)
    (hrem : augRemBound
      (ClockLeaves.ofFamilies emit addr sel cmp family alu (w + 1) (busWidth r (w + 1) s.pc t) p)
      (ClockLeaves.ofFamilies emit addr sel cmp family alu (w + 1)
        (busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t)) (writerInstructions dst))
      r w n t s.pc advice.length ≤ rem) :
    let D := augmentedDagSlice emit addr sel cmp family alu w n t p s.pc dst advice.length base
      addrs vals
    (D.terminalPortWith D.cache D.allGates budget rem D.root L.wireCount wire).1 =
      some (PairSweep.upstream L (PairSweep.circuitConsumerMemory
        (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst hfit) L
        ((finCongr hcount).trans (PairSweep.consumerOrder _)) rest) wire L.count) := by
  dsimp only
  rw [augmentedDagSlice_terminalPortWith_eq emit addr sel cmp family alu w n t p s.pc dst hr ht
    hfit advice.length base 0 addrs vals (advice.map (·.1.val)) (advice.map (·.2.val)) hbg hrem]
  have hV := (augmentedDagSlice_spec emit addr sel cmp family alu w n t p s.pc dst hfit
    advice.length 0 (advice.map (·.1.val)) (advice.map (·.2.val))).1
  have hR := augmentedDag_realizes emit addr sel cmp family alu w n t p s advice dst hfit
  dsimp only [augmentedDag] at hV hR
  generalize hD : augmentedDagSlice emit addr sel cmp family alu w n t p s.pc dst advice.length 0
    (advice.map (·.1.val)) (advice.map (·.2.val)) = D at hV hR ⊢
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (upstreamWith_isSome_iff.2
    (prevConsumerWith_ne_unknown_of_slice emit addr sel cmp family alu w n t p s.pc dst hr
      (by omega) hfit (by omega) hbg hrem hD wire _))
  exact hu.trans (congrArg some (terminalPortWith_eq hV.1 hV.2.1 D.cache_valid hR.code hcount
    rest hu))

/-- **Pair words of advice slices.** Let `r` and `t` be positive with `2 ≤ advice.length + t`, let
the writer fit, the budget be at least three and the step budget `rem` at least `augRemBound`, and
let the layout `L` count the consumers of `PublicCount.augmentedGraphCircuit` on registers `s` and
the advice `advice`, with `inp` inputs. For a window `[kLo, kLo + cnt)` of consumers, compute the
advice rows `adviceLinkSliceRange` on the empty slice. Then at every consumer `k < L.count` of the
window, `Dag.pairWordsWith` at the root of `augmentedDagSlice` on those rows of the advice gives the
words `PairSweep.pairWords` of that circuit. -/
theorem augmentedDagSlice_pairWordsWith_eq_pairWords (hr : 0 < r) (ht : 0 < t)
    (hfit : WriterFits r (w + 1) n t) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1)))) (hadv : 2 ≤ advice.length + t)
    {L : PairSweep.Layout}
    (hcount : L.count = (PairSweep.orderedConsumers
      (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst hfit)).length)
    (rest : ℕ → ℕ) {budget rem kLo cnt k : ℕ} (hbg : 3 ≤ budget) (hk₁ : kLo ≤ k)
    (hk₂ : k < kLo + cnt) (hk : k < L.count)
    (hrem : augRemBound
      (ClockLeaves.ofFamilies emit addr sel cmp family alu (w + 1) (busWidth r (w + 1) s.pc t) p)
      (ClockLeaves.ofFamilies emit addr sel cmp family alu (w + 1)
        (busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t)) (writerInstructions dst))
      r w n t s.pc advice.length ≤ rem) :
    let D₀ := augmentedDagSlice emit addr sel cmp family alu w n t p s.pc dst advice.length 0 [] []
    let range :=
      adviceLinkSliceRange D₀ D₀.cache (augmentedDagAdviceSubIdx t p) advice.length t kLo cnt
    let D := augmentedDagSlice emit addr sel cmp family alu w n t p s.pc dst advice.length range.1
      (((advice.map (·.1.val)).drop range.1).take range.2)
      (((advice.map (·.2.val)).drop range.1).take range.2)
    let inp := (PublicClock.clockWidth (OutputBuses.rowWidth r (busWidth r (w + 1) s.pc t))
      ((w + 1) + 1) t + PublicClock.clockWidth (OutputBuses.rowWidth 40
      (busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t))) ((w + 1) + 1)
      (writerTicks (w + 1) n t)) + Jobs.Writer.StreamPipeline.bitCount (w + 1) n t
    (D.pairWordsWith D.cache D.allGates budget rem inp D.root L.wireCount k).1 =
      some (PairSweep.pairWords L (PairSweep.circuitConsumerMemory
        (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst hfit) L
        ((finCongr hcount).trans (PairSweep.consumerOrder _)) rest) k) := by
  intro D₀ range D₁ inp
  set addrs := advice.map (·.1.val)
  set vals := advice.map (·.2.val)
  have hEq₁ : augmentedDagSlice emit addr sel cmp family alu w n t p s.pc dst advice.length range.1
      ((addrs.drop range.1).take range.2) ((vals.drop range.1).take range.2) = D₁ := rfl
  have hrangeEq : range = adviceLinkSliceRange D₁ D₁.cache (augmentedDagAdviceSubIdx t p)
      advice.length t kLo cnt :=
    (augmentedDagSlice_adviceSliceRange_eq emit addr sel cmp family alu w n t p s.pc dst
      advice.length 0 range.1 [] [] ((addrs.drop range.1).take range.2)
      ((vals.drop range.1).take range.2) _ kLo cnt).2
  have hC := augmentedDagSlice_cache_eq emit addr sel cmp family alu w n t p s.pc dst
    advice.length range.1 0 ((addrs.drop range.1).take range.2)
    ((vals.drop range.1).take range.2) addrs vals
  have hV₁ := (hEq₁ ▸ (augmentedDagSlice_spec emit addr sel cmp family alu w n t p s.pc dst hfit
    advice.length range.1 ((addrs.drop range.1).take range.2)
    ((vals.drop range.1).take range.2)).1).1
  have hV := (augmentedDagSlice_spec emit addr sel cmp family alu w n t p s.pc dst hfit
    advice.length 0 addrs vals).1
  have hR := augmentedDag_realizes emit addr sel cmp family alu w n t p s advice dst hfit
  dsimp only [augmentedDag] at hV hR
  rw [hEq₁] at hC
  generalize hD : augmentedDagSlice emit addr sel cmp family alu w n t p s.pc dst advice.length 0
    addrs vals = D at hV hR hC
  clear_value D₁ range D₀
  -- The words on the whole advice are those of the pair sweep.
  have hk' : k < D.consumerCount D.root := by
    rwa [consumerCount_eq_length_orderedConsumers hR.code, ← hcount]
  obtain ⟨vec, hvec⟩ := Option.isSome_iff_exists.1 (pairWordsWith_isSome hV.1 D.cache_valid
    (n := inp) (wireCount := L.wireCount) hk' fun w' _ => upstreamWith_isSome_iff.2
      (prevConsumerWith_ne_unknown_of_slice emit addr sel cmp family alu w n t p s.pc dst hr ht hfit
        hadv hbg hrem hD w' _))
  rw [← pairWordsWith_eq hV.1 hV.2.1 D.cache_valid hR.code hcount rest hvec, ← hvec]
  -- The words on the slice are those on the whole advice.
  obtain ⟨st, w0, h⟩ := augmentedDagSlice_slotAgreement emit addr sel cmp family alu w n t p s.pc
    dst hfit hadv hEq₁ hD
  rw [hrangeEq] at h
  obtain ⟨hLk, hPrev⟩ := h.window hk₁ hk₂
  rw [pairWordsWith_fst hV₁ D₁.cache_valid, pairWordsWith_fst hV.1 D.cache_valid,
    consumerAt_eq_slots hV₁, consumerAt_eq_slots hV.1, consumerWire_eq_allWires hV₁,
    consumerWire_eq_allWires hV.1]
  simp only [upstreamWith_eq_listPrevIdx emit addr sel cmp family alu w n t p s.pc dst hr ht hfit
    hadv hbg hrem hEq₁, upstreamWith_eq_listPrevIdx emit addr sel cmp family alu w n t p s.pc dst hr
    ht hfit hadv hbg hrem hD]
  simp only [hLk, hPrev]
  rw [h.slots, h.outputs, hC.1, hC.2]

end AugmentedDag

end Cslib.WordRAM.RegisterTrace.Compiler
