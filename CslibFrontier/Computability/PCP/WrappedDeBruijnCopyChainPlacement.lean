/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.WrappedDeBruijnCopyChainPorts
public import CslibFrontier.Computability.PCP.WrappedDeBruijnEncodedClause
public import CslibFrontier.Computability.PCP.WrappedDeBruijnTableRoute
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime

/-!
# Placing copy-chain wires on a wrapped de Bruijn graph

The completed copy-chain port table determines the routing switches, and its
source column selects exactly the routes needed by occupied input pins. These
wires run from layer zero to layer `m - 1`, leaving the last layer for gates.
The clause compiler also checks that the designated original wire is true on
that last layer. The native compiler emits the full encoded clause list in the same
order as the typed compiler.

## Main definitions

* `Cslib.PCP.wrappedDeBruijnCopyChainAccepts`: the local wire and gate predicate
  on the circuit's three queried colors.
* `Cslib.PCP.wrappedDeBruijnCopyChainColoring`: the compiled coloring
  instance with copy-chain gates and wires to their suppliers.
* `Cslib.PCP.wrappedDeBruijnCopyChainClauses`: the local clauses of the compiled gate code,
  with a designated label required to be true.
* `Cslib.PCP.wrappedDeBruijnCopyChainEncodedClauses`: the same ordered clauses with
  serialized anchors and unary layers.
* `Cslib.PCP.wrappedDeBruijnCopyChainSegmentWire`: the native query for outgoing wires
  inside the routing segment.
* `Cslib.PCP.wrappedDeBruijnCopyChainWireBit`: the native wire query including the return
  edges at the routing endpoint.
* `Cslib.PCP.wrappedDeBruijnCopyChainGateRow`: read a gate row from a raw word of
  the selected width with zero end bits. The typed placement checks the layer.
  Use `Cslib.PCP.wrappedDeBruijnCopyChainGateRow_apply` to rewrite a query to
  the word checks and numeric row lookup.
* `Cslib.PCP.wrappedDeBruijnCopyChainClausePolarities`: emit the polarities for
  one queried vertex, with a separate layer for evaluating gates.

## Main results

* `Cslib.PCP.exists_color_wrappedDeBruijnCopyChainWires`: arbitrary colors on
  occupied input pins extend along compiled wires to their supplying ports.
* `Cslib.PCP.exists_color_wrappedDeBruijnCopyChainColoring_iff`: the compiled
  wires and gates admit precisely the assignments satisfying the copy-chain
  gate equations.
* `Cslib.PCP.exists_color_wrappedDeBruijnCopyChainProgram_iff`: restricting a
  valid coloring to the original wire labels recovers the program trace.
* `Cslib.PCP.satisfiable_wrappedDeBruijnCopyChainClauses_iff`: the compiled clauses are
  satisfiable exactly when some input makes the designated wire true.
* `Cslib.PCP.length_wrappedDeBruijnCopyChainClauses_le`: at most eight clauses per vertex,
  plus eight for the designated output.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnCopyChainSegmentWire`: native polynomial
  time for querying the compiled routing segment.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnCopyChainWireBit`: native polynomial
  time for querying the complete copy-chain wiring.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnCopyChainGateRow`: native polynomial
  time for reading the gate row of a raw word.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnCopyChainGateValue`: native polynomial
  time for reading and evaluating a gate at a raw word on two supplied bits.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnCopyChainClausePolarities`: native
  compilation of the polarities at one queried vertex.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnCopyChainEncodedClauses`: native
  compilation of the full encoded clause list.
-/

public section

namespace Cslib.PCP

open Cslib.Circuits Cslib.Circuits.Boolean
open Turing.MultiTapeTM ComputableInPolyTime

private def copyChainSourceWord {width : ℕ}
    (gate : (Fin width → ZMod 2) → Option (Bool → Bool → Bool)) :
    ({g // (gate g).isSome} × ZMod 2) ↪ (Fin (width + 2) → ZMod 2) :=
  ((Function.Embedding.subtype _).prodMap (Function.Embedding.refl _)).trans
    (wrappedDeBruijnGateInputWord width)

private theorem mem_copyChainSourceWord_iff {width : ℕ} (inputs : ℕ)
    (gates : List (Op × List ℕ))
    (hargs : ∀ gate ∈ gates, ∀ j ∈ gate.2, j < inputs + gates.length)
    (hroom : inputs + 5 * gates.length ≤ 2 ^ width) (w : Fin (width + 2) → ZMod 2) :
    let rows := copyChainGateRows inputs gates
    let gate := copyChainWordGate (BitString.zmodEquivFin width) inputs rows
    w ∈ wrappedDeBruijnCopyChainSources width inputs rows ↔
      ∃ p, copyChainSourceWord gate p = w := by
  intro rows gate
  refine (mem_wrappedDeBruijnCopyChainSources inputs gates hargs hroom w).trans ?_
  exact ⟨fun ⟨g, hg, b, hw⟩ => ⟨(⟨g, hg⟩, b), hw.symm⟩,
    fun ⟨p, hw⟩ => ⟨p.1.val, p.1.property, p.2, hw.symm⟩⟩

/-- Compile the routing segment of the copy-chain circuit. At each occupied pin,
the color at its input port on layer zero equals the color at its supplier's
output port on layer `m - 1`. The selected wire constraints permit any assignment
of colors to the occupied pins. The gate constraints belong to the last layer. -/
theorem exists_color_wrappedDeBruijnCopyChainWires {A : Type*} [Inhabited A] {m : ℕ}
    (inputs : ℕ) (gates : List (Op × List ℕ))
    (hargs : ∀ gate ∈ gates, ∀ j ∈ gate.2, j < inputs + gates.length)
    (hclock : (wrappedDeBruijnCopyChainWidth inputs gates.length + 2) ^ 2 + 1 ≤ m) :
    let width := wrappedDeBruijnCopyChainWidth inputs gates.length
    let index := BitString.zmodEquivFin width
    let rows := copyChainGateRows inputs gates
    let gate := copyChainWordGate index inputs rows
    let supply := copyChainWordSupply index inputs gates hargs
      (wrappedDeBruijnCopyChainWidth_spec inputs gates.length).1
    let sources := wrappedDeBruijnCopyChainSources width inputs rows
    let table := wrappedDeBruijnCopyChainCircuitTable inputs gates
    let switches := wrappedDeBruijnRoutingTables (width + 2) (m - 1) table
    let wire := wrappedDeBruijnSelectedWire switches sources (0 : Fin (m + 1)) (m - 1)
    ∀ val : ({g // (gate g).isSome} × ZMod 2) → A,
      ∃ color : WrappedDeBruijnVertex (width + 1) m → A,
        (∀ v, (wrappedDeBruijnWireInstance A (width + 1) m wire).Valid color v) ∧
        ∀ p : {g // (gate g).isSome} × ZMod 2,
          color ⟨wrappedDeBruijnGateInputWord width (p.1.val, p.2), 0⟩ = val p ∧
            color ⟨wrappedDeBruijnGateOutputWord width (supply p), Fin.ofNat _ (m - 1)⟩ =
              val p := by
  intro width index rows gate supply sources table switches wire val
  let src := copyChainSourceWord gate
  have hroom := (wrappedDeBruijnCopyChainWidth_spec inputs gates.length).1
  obtain ⟨π, hlen, hlookup, hports⟩ :=
    wrappedDeBruijnCopyChainTable_spec inputs gates hargs hroom
  have hsrc (p) : src p ∈ sources :=
    (mem_copyChainSourceWord_iff inputs gates hargs hroom (src p)).mpr ⟨p, rfl⟩
  let values := Function.extend src val (fun _ => default)
  obtain ⟨color, hstart, hvalid, hfinish⟩ :=
    exists_color_wrappedDeBruijnSelectedWire table π sources (0 : Fin (m + 1)) (m - 1)
      (Nat.le_sub_of_add_le hclock) (Nat.sub_le _ _) hlen hlookup (fun w => values w.val)
  refine ⟨color, hvalid, fun p =>
    ⟨(hstart ⟨src p, hsrc p⟩).trans (src.injective.extend_apply _ _ p), ?_⟩⟩
  have h := (hfinish ⟨src p, hsrc p⟩).trans (src.injective.extend_apply _ _ p)
  rw [show π (src p) = wrappedDeBruijnGateOutputWord width (supply p) from
    hports p.1.val p.1.property p.2, zero_add] at h
  exact h

private def copyChainReturnWireBits (pairs : List (ℕ × ℕ)) (word : List Bool) : Option Bool :=
  if pairs.any (fun p => decide (p.2 = ofBits word)) then some (word.getLastD false)
  else none

/-- A supplying port carries a wire along the bit that returns to its gate. -/
private def copyChainReturnWire {width : ℕ} (pairs : List (ℕ × ℕ))
    (word : Fin (width + 2) → ZMod 2) : Option (ZMod 2) :=
  (copyChainReturnWireBits pairs (BitString.zmodToBits word)).map BitString.bitEquiv.symm

private theorem copyChainReturnWire_apply {width : ℕ} (pairs : List (ℕ × ℕ))
    (word : Fin (width + 2) → ZMod 2) : copyChainReturnWire pairs word =
  if pairs.any (fun p => decide (p.2 = (BitString.zmodEquivFin (width + 2) word).val)) then
    some (-word (Fin.last (width + 1)))
  else none := by
  unfold copyChainReturnWire copyChainReturnWireBits
  rw [show ofBits (BitString.zmodToBits word) = (BitString.zmodEquivFin (width + 2) word).val from
    ofBits_ofFn _, BitString.zmodToBits_getLastD, ZMod.neg_eq_self_mod_two]
  split_ifs <;> simp

private theorem copyChainReturnWire_eq_some_iff {width : ℕ} (inputs : ℕ)
    (gates : List (Op × List ℕ))
    (hargs : ∀ gate ∈ gates, ∀ j ∈ gate.2, j < inputs + gates.length)
    (hroom : inputs + 5 * gates.length ≤ 2 ^ width)
    (word : Fin (width + 2) → ZMod 2) (b : ZMod 2) :
    copyChainReturnWire (wrappedDeBruijnCopyChainPairs width inputs
        (copyChainGateRows inputs gates)) word = some b ↔
      ∃ p : {g // (copyChainWordGate (BitString.zmodEquivFin width) inputs
          (copyChainGateRows inputs gates) g).isSome} × ZMod 2,
        wrappedDeBruijnGateOutputWord width
            (copyChainWordSupply (BitString.zmodEquivFin width) inputs gates hargs hroom p) = word ∧
          b = (copyChainWordSupply (BitString.zmodEquivFin width) inputs gates hargs hroom p).2 :=
  by
  let rows := copyChainGateRows inputs gates
  let pairs := wrappedDeBruijnCopyChainPairs width inputs rows
  let idx := BitString.zmodEquivFin (width + 2)
  let supply := copyChainWordSupply (BitString.zmodEquivFin width) inputs gates hargs hroom
  let out (p : {g // (copyChainWordGate (BitString.zmodEquivFin width) inputs rows g).isSome} ×
      ZMod 2) := wrappedDeBruijnGateOutputWord width (supply p)
  obtain ⟨_, _, _, hpairs⟩ := wrappedDeBruijnCopyChainPairs_spec inputs gates hargs hroom
  have htest :
      pairs.any (fun p => decide (p.2 = (idx word).val)) = true ↔ ∃ p, out p = word := by
    simp only [List.any_eq_true, decide_eq_true_eq, show ∀ p, p ∈ pairs ↔ _ from hpairs]
    exact ⟨fun ⟨_, ⟨g, hg, bit, rfl⟩, hw⟩ =>
        ⟨(⟨g, hg⟩, bit), idx.injective (Fin.val_injective hw)⟩,
      fun ⟨⟨g, bit⟩, hw⟩ =>
        ⟨_, ⟨g.val, g.property, bit, rfl⟩, congrArg (fun x => (idx x).val) hw⟩⟩
  have hbit (p) (hp : out p = word) : -word (Fin.last (width + 1)) = (supply p).2 := by
    rw [← hp]
    change -((Fin.snoc (Fin.snoc (supply p).1 0) (-(supply p).2) :
      Fin (width + 2) → ZMod 2) (Fin.last _)) = _
    rw [Fin.snoc_last, neg_neg]
  rw [copyChainReturnWire_apply]
  split_ifs with h
  · obtain ⟨p, hp⟩ := htest.mp h
    exact ⟨fun hb => ⟨p, hp, (Option.some.inj hb).symm.trans (hbit p hp)⟩,
      fun ⟨q, hq, hb⟩ => congrArg some ((hbit q hq).trans hb.symm)⟩
  · exact ⟨(fun hb => nomatch hb), fun ⟨p, hp, _⟩ => (h (htest.mpr ⟨p, hp⟩)).elim⟩

/-- A raw wire query for a copy-chain routing segment starting at layer zero,
including its return layer. -/
structure WrappedDeBruijnCopyChainWireQuery where
  /-- The input count of the Boolean program. -/
  inputs : ℕ
  /-- The gate code, with binary wire indices. -/
  gates : List (Op × List ℕ)
  /-- The number of steps in the routing segment. -/
  steps : ℕ
  /-- The layer at the queried vertex. -/
  stage : ℕ
  /-- The physical word at the queried vertex, least significant bit first. -/
  word : List Bool

/-- Frame the unary input count, gate code, unary segment length and stage, and queried bits. -/
enc_structure encWrappedDeBruijnCopyChainWireQuery : WrappedDeBruijnCopyChainWireQuery where
  inputs : encUnary, gates : (encList encGate), steps : encUnary, stage : encUnary, word : encBits

/-- Query the outgoing wire on a selected route, strictly before the segment endpoint. -/
def wrappedDeBruijnCopyChainSegmentWire (inputs : ℕ) (gates : List (Op × List ℕ)) (steps : ℕ) :
    ℕ → List Bool → Option Bool :=
  let width := wrappedDeBruijnCopyChainWidth inputs gates.length
  let rows := copyChainGateRows inputs gates
  let table := wrappedDeBruijnCopyChainCircuitTable inputs gates
  let switches := wrappedDeBruijnRoutingTables (width + 2) steps table
  let sources := (wrappedDeBruijnCopyChainSources width inputs rows).map BitString.zmodToBits
  fun stage word => wrappedDeBruijnTableWire ⟨switches, sources, steps, stage, word⟩

/-- The raw query on a serialized vertex is the selected-route wire lookup starting at zero. -/
theorem wrappedDeBruijnCopyChainSegmentWire_eq {m : ℕ} (inputs : ℕ) (gates : List (Op × List ℕ))
    (steps : ℕ)
    (v : WrappedDeBruijnVertex (wrappedDeBruijnCopyChainWidth inputs gates.length + 1) m) :
    let width := wrappedDeBruijnCopyChainWidth inputs gates.length
    let table := wrappedDeBruijnCopyChainCircuitTable inputs gates
    let sources := wrappedDeBruijnCopyChainSources width inputs (copyChainGateRows inputs gates)
    (wrappedDeBruijnCopyChainSegmentWire inputs gates steps v.layer.val
      (BitString.zmodToBits v.word)).map BitString.bitEquiv.symm =
      wrappedDeBruijnSelectedWire (wrappedDeBruijnRoutingTables (width + 2) steps table)
        sources 0 steps v := by
  simp [wrappedDeBruijnCopyChainSegmentWire, wrappedDeBruijnSelectedWire_apply]

/-- Compile the routing tables and query a segment wire in native polynomial time. The
certificate also covers raw gate codes and stages outside the segment. -/
theorem computableInPolyTime_wrappedDeBruijnCopyChainSegmentWire :
    ComputableInPolyTime
      (fun q => wrappedDeBruijnCopyChainSegmentWire q.inputs q.gates q.steps q.stage q.word)
      encWrappedDeBruijnCopyChainWireQuery (encOption encBool) := by
  have := computableInPolyTime_wrappedDeBruijnCopyChainWidth
  have := computableInPolyTime_copyChainGateRows
  have := computableInPolyTime_wrappedDeBruijnCopyChainCircuitTable
  have := computableInPolyTime_wrappedDeBruijnCopyChainSources
  have := computableInPolyTime_wrappedDeBruijnRoutingTables
  exact computableInPolyTime_wrappedDeBruijnTableWire.comp
    (encWrappedDeBruijnTableWireQuery_mk_polyTime (by polytime) (by polytime)
      (by polytime) (by polytime) (by polytime))

/-- Query a wire along the compiled segment or across its return edge. At the endpoint,
the queried bit list must have the routing word width. -/
def wrappedDeBruijnCopyChainWireBit (inputs : ℕ) (gates : List (Op × List ℕ)) (steps : ℕ) :
    ℕ → List Bool → Option Bool :=
  let width := wrappedDeBruijnCopyChainWidth inputs gates.length
  let rows := copyChainGateRows inputs gates
  let pairs := wrappedDeBruijnCopyChainPairs width inputs rows
  let segmentWire := wrappedDeBruijnCopyChainSegmentWire inputs gates steps
  fun stage word => if stage = steps then
    if word.length = width + 2 then copyChainReturnWireBits pairs word else none
  else segmentWire stage word

/-- At the endpoint a correctly sized word follows the high bit of its supplying port.
At other layers the query uses the routing segment. -/
theorem wrappedDeBruijnCopyChainWireBit_apply (inputs : ℕ) (gates : List (Op × List ℕ))
    (steps stage : ℕ) (word : List Bool) :
    let width := wrappedDeBruijnCopyChainWidth inputs gates.length
    let pairs := wrappedDeBruijnCopyChainPairs width inputs (copyChainGateRows inputs gates)
    wrappedDeBruijnCopyChainWireBit inputs gates steps stage word =
      if stage = steps then
        if word.length = width + 2 then
          if pairs.any (fun p => decide (p.2 = ofBits word)) then some (word.getLastD false)
          else none
        else none
      else wrappedDeBruijnCopyChainSegmentWire inputs gates steps stage word := by
  rfl

/-- The native polynomial-time query handles both routing-segment and return wires. -/
theorem computableInPolyTime_wrappedDeBruijnCopyChainWireBit :
    ComputableInPolyTime
      (fun q => wrappedDeBruijnCopyChainWireBit q.inputs q.gates q.steps q.stage q.word)
      encWrappedDeBruijnCopyChainWireQuery (encOption encBool) := by
  have := computableInPolyTime_wrappedDeBruijnCopyChainWidth
  have := computableInPolyTime_copyChainGateRows
  have := computableInPolyTime_wrappedDeBruijnCopyChainPairs
  have := computableInPolyTime_wrappedDeBruijnCopyChainSegmentWire
  have := ComputableInDegree.bitsGetLast?.computableInPolyTime
  have hreturn : ComputableInPolyTime (fun p : List (ℕ × ℕ) × List Bool =>
      copyChainReturnWireBits p.1 p.2)
      (encProd (encList (encProd encNat encNat)) encBits) (encOption encBool) := by
    polytime [copyChainReturnWireBits]
  have hwidthOK : ComputableInPolyTime
      (fun q => decide (q.word.length = wrappedDeBruijnCopyChainWidth q.inputs q.gates.length + 2))
      encWrappedDeBruijnCopyChainWireQuery encBool :=
    decide_eq' (encB := encUnary) (by polytime) (by polytime)
  polytime [wrappedDeBruijnCopyChainWireBit]

/-- Use the certified raw lookup on the serialization of a typed vertex. -/
private def wrappedDeBruijnCopyChainWire {m : ℕ} (inputs : ℕ) (gates : List (Op × List ℕ)) :
    WrappedDeBruijnVertex (wrappedDeBruijnCopyChainWidth inputs gates.length + 1) m →
      Option (ZMod 2) :=
  let wire := wrappedDeBruijnCopyChainWireBit inputs gates (m - 1)
  fun v => (wire v.layer.val (BitString.zmodToBits v.word)).map BitString.bitEquiv.symm

private def copyChainGateRowWith (inputs width : ℕ) (rows : List CopyChainGateRow)
    (word : List Bool) : Option CopyChainGateRow :=
  if decide (word.length = width + 2) && !word.headD false && !word.getLastD false then
    copyChainGateRowAt inputs rows (ofBits word.dropLast.tail)
  else none

/-- Read a gate row from a raw vertex word. The word must have the selected label width
plus two bits, both end bits must be zero, and the little-endian label between them
must name an occupied row. All other words return `none`. -/
def wrappedDeBruijnCopyChainGateRow (inputs : ℕ) (gates : List (Op × List ℕ)) :
    List Bool → Option CopyChainGateRow :=
  let width := wrappedDeBruijnCopyChainWidth inputs gates.length
  let rows := copyChainGateRows inputs gates
  copyChainGateRowWith inputs width rows

/-- At the selected width with zero end bits, the interior label indexes the gate table.
Words of other lengths or with a nonzero end bit return `none`. -/
theorem wrappedDeBruijnCopyChainGateRow_apply (inputs : ℕ) (gates : List (Op × List ℕ))
    (word : List Bool) :
    wrappedDeBruijnCopyChainGateRow inputs gates word =
      if word.length = wrappedDeBruijnCopyChainWidth inputs gates.length + 2 ∧
          word.headD false = false ∧ word.getLastD false = false then
        copyChainGateRowAt inputs (copyChainGateRows inputs gates) (ofBits word.dropLast.tail)
      else none := by
  simp [wrappedDeBruijnCopyChainGateRow, copyChainGateRowWith, Bool.and_assoc]

/-- Read a gate row in native polynomial time from the unary input count, the gate code,
and a raw vertex word. -/
theorem computableInPolyTime_wrappedDeBruijnCopyChainGateRow :
    ComputableInPolyTime (fun p => wrappedDeBruijnCopyChainGateRow p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary (encList encGate)) encBits)
      (encSilentOption encCopyChainGateRow) := by
  have := computableInPolyTime_wrappedDeBruijnCopyChainWidth
  have := computableInPolyTime_copyChainGateRows
  have := computableInPolyTime_copyChainGateRowAt
  have := ComputableInDegree.bitsDropLast.computableInPolyTime
  have := ComputableInDegree.bitsGetLast?.computableInPolyTime
  have := headD (encA := encBool) (encL := encBits) false
  have hwidthOK : ComputableInPolyTime
      (fun p : (ℕ × List (Op × List ℕ)) × List Bool =>
        decide (p.2.length = wrappedDeBruijnCopyChainWidth p.1.1 p.1.2.length + 2))
      (encProd (encProd encUnary (encList encGate)) encBits) encBool :=
    decide_eq' (encB := encUnary) (by polytime) (by polytime)
  exact ite (by polytime) (by polytime) (const none)

/-- Read and evaluate a gate from the unary input count, gate code, raw word and two
supplied input bits. An absent row gives `none`. -/
theorem computableInPolyTime_wrappedDeBruijnCopyChainGateValue :
    ComputableInPolyTime
      (fun p => (wrappedDeBruijnCopyChainGateRow p.1.1.1 p.1.1.2 p.1.2).map
        (fun row => row.eval p.2.1 p.2.2))
      (encProd (encProd (encProd encUnary (encList encGate)) encBits) (encProd encBool encBool))
      (encSilentOption encBool) := by
  have := computableInPolyTime_wrappedDeBruijnCopyChainGateRow
  have := computableInPolyTime_copyChainGateRowEval
  polytime

/-- Evaluate the decoded gate row when the vertex lies on the final layer. -/
private def wrappedDeBruijnCopyChainGate {m : ℕ}
    (inputs : ℕ) (gates : List (Op × List ℕ)) :
    WrappedDeBruijnVertex (wrappedDeBruijnCopyChainWidth inputs gates.length + 1) m →
      Option (Bool → Bool → Bool) :=
  let row := wrappedDeBruijnCopyChainGateRow inputs gates
  fun v => if v.layer = Fin.last m then
    (row (BitString.zmodToBits v.word)).map CopyChainGateRow.eval
  else none

private theorem wrappedDeBruijnCopyChainGate_eq {m : ℕ}
    (inputs : ℕ) (gates : List (Op × List ℕ)) :
    let width := wrappedDeBruijnCopyChainWidth inputs gates.length
    let rows := copyChainGateRows inputs gates
    let gate := copyChainWordGate (BitString.zmodEquivFin width) inputs rows
    wrappedDeBruijnCopyChainGate (m := m) inputs gates = wrappedDeBruijnGateAt gate := by
  intro width rows gate
  funext ⟨word, layer⟩
  let label := Fin.tail (Fin.init word)
  have hshape : wrappedDeBruijnGateWord width label = word ↔
      word 0 = 0 ∧ word (Fin.last (width + 1)) = 0 := by
    change (Fin.snoc (Fin.cons 0 label) 0 : Fin (width + 2) → ZMod 2) = word ↔ _
    refine ⟨fun h => ⟨(congrFun h.symm 0).trans (by rw [Fin.snoc_apply_zero, Fin.cons_zero]),
      (congrFun h.symm _).trans (Fin.snoc_last ..)⟩, fun ⟨hfirst, hlast⟩ => ?_⟩
    have hinit : Fin.cons 0 label = Fin.init word := by
      change Fin.init word 0 = 0 at hfirst
      rw [← hfirst, Fin.cons_self_tail]
    rw [hinit, ← hlast, Fin.snoc_init_self]
  have hdecode : (BitString.zmodToBits word).dropLast.tail = BitString.zmodToBits label := by
    rw [BitString.zmodToBits_splitEnds, ← List.cons_append, List.dropLast_concat]
    rfl
  have hguard : (BitString.zmodToBits word).length =
        wrappedDeBruijnCopyChainWidth inputs gates.length + 2 ∧
      (BitString.zmodToBits word).headD false = false ∧
      (BitString.zmodToBits word).getLastD false = false ↔
      wrappedDeBruijnGateWord width label = word := by
    rw [BitString.length_zmodToBits, congrArg (·.headD false) (BitString.zmodToBits_splitEnds word),
      BitString.zmodToBits_getLastD, List.headD_cons, hshape]
    simp [width, show ∀ b : ZMod 2, BitString.bitEquiv b = false ↔ b = 0 from fun b =>
      BitString.bitEquiv.map_eq_zero_iff (x := b)]
  have hrow : (wrappedDeBruijnCopyChainGateRow inputs gates (BitString.zmodToBits word)).map
      CopyChainGateRow.eval =
      if wrappedDeBruijnGateWord width label = word then gate label else none := by
    simp only [wrappedDeBruijnCopyChainGateRow_apply, hguard, hdecode,
      show ofBits (BitString.zmodToBits label) = (BitString.zmodEquivFin width label).val from
        ofBits_ofFn _]
    split <;> rfl
  have hgl {g} (hg : (⟨wrappedDeBruijnGateWord width g, Fin.last m⟩ :
      WrappedDeBruijnVertex (width + 1) m) = ⟨word, layer⟩) : g = label := by
    simpa only [tail_init_wrappedDeBruijnGateWord] using
      congrArg (fun v => Fin.tail (Fin.init v.word)) hg
  apply Option.ext
  intro f
  rw [wrappedDeBruijnGateAt_eq_some_iff]
  simp only [wrappedDeBruijnCopyChainGate, hrow]
  split_ifs with hl hw
  · exact ⟨fun hf => ⟨label, WrappedDeBruijnVertex.ext hw hl.symm, hf⟩,
      fun ⟨_, hg, hf⟩ => hgl hg ▸ hf⟩
  · exact ⟨(fun h => nomatch h), fun ⟨_, hg, _⟩ =>
      hw (hgl hg ▸ congrArg WrappedDeBruijnVertex.word hg)⟩
  · exact ⟨(fun h => nomatch h), fun ⟨_, hg, _⟩ =>
      hl (congrArg WrappedDeBruijnVertex.layer hg).symm⟩

/-- A constant gate at label zero is found only at the full width with both end bits zero. -/
private example :
    let gates : List (Op × List ℕ) := [(.const true, [])]
    let row := wrappedDeBruijnCopyChainGateRow 0 gates
    (row (List.replicate 5 false)).isSome ∧
      row (List.replicate 4 false) = none ∧
      row (List.replicate 6 false) = none ∧
      row (true :: List.replicate 4 false) = none ∧
      row (List.replicate 4 false ++ [true]) = none := by
  have hwidth : wrappedDeBruijnCopyChainWidth 0 1 = 3 := by decide
  dsimp only
  simp [wrappedDeBruijnCopyChainGateRow_apply, hwidth, copyChainGateRowAt, length_copyChainGateRows,
    List.replicate_succ, ofBits]

/-- Check the compiled wire and gate at the queried vertex. -/
def wrappedDeBruijnCopyChainAccepts (inputs : ℕ) (gates : List (Op × List ℕ))
    (m : ℕ) :
    WrappedDeBruijnVertex (wrappedDeBruijnCopyChainWidth inputs gates.length + 1) m →
      (Fin 3 → Bool) → Prop :=
  let width := wrappedDeBruijnCopyChainWidth inputs gates.length
  (wrappedDeBruijnWireGateInstance (width + 1) m (wrappedDeBruijnCopyChainWire inputs gates)
    (wrappedDeBruijnCopyChainGate inputs gates)).accepts

private def copyChainAcceptsBits (q : WrappedDeBruijnCopyChainWireQuery) (gateLayer : ℕ)
    (colors : BitString 3) : Bool :=
  let wire := wrappedDeBruijnCopyChainWireBit q.inputs q.gates q.steps q.stage q.word
  let gate := if q.stage = gateLayer then
    (wrappedDeBruijnCopyChainGateRow q.inputs q.gates q.word).map
      (fun row => row.eval (colors 1) (colors 2))
  else none
  wrappedDeBruijnLocalAccepts (wire.map BitString.bitEquiv.symm) gate colors

private theorem computableInPolyTime_copyChainAcceptsBits :
    ComputableInPolyTime
      (fun a => copyChainAcceptsBits a.1.1 a.1.2 a.2)
      (encProd (encProd encWrappedDeBruijnCopyChainWireQuery encUnary) (encPi encBool))
      encBool := by
  have := computableInPolyTime_wrappedDeBruijnCopyChainWireBit
  have := computableInPolyTime_wrappedDeBruijnCopyChainGateValue
  have : ComputableInPolyTime (fun p : Option Bool × Option Bool × BitString 3 =>
      wrappedDeBruijnLocalAccepts (p.1.map BitString.bitEquiv.symm) p.2.1 p.2.2)
      (encProd (encOption encBool) (encProd (encSilentOption encBool) (encPi encBool))) encBool :=
    of_finite _
  polytime [copyChainAcceptsBits]

private def copyChainLocalPolarities (wire : Option Bool) (gateRow : Option CopyChainGateRow) :
    List (BitString 3) :=
  match wire, gateRow with
  | none, none => []
  | _, _ =>
    let wireDir := wire.map BitString.bitEquiv.symm
    wrappedDeBruijnClausePolarities fun colors =>
      wrappedDeBruijnLocalAccepts wireDir
        (gateRow.map fun row => row.eval (colors 1) (colors 2)) colors

private theorem copyChainLocalPolarities_eq (wire : Option Bool)
    (gateRow : Option CopyChainGateRow) :
    copyChainLocalPolarities wire gateRow =
      wrappedDeBruijnClausePolarities fun colors =>
        wrappedDeBruijnLocalAccepts (wire.map BitString.bitEquiv.symm)
          (gateRow.map fun row => row.eval (colors 1) (colors 2)) colors := by
  cases wire <;> cases gateRow <;> try rfl
  refine (List.eq_nil_iff_forall_not_mem.mpr fun p => ?_).symm
  rw [show p = fun i => !(!p i) by simp, mem_wrappedDeBruijnClausePolarities_iff]
  simpa using (wrappedDeBruijnLocalAccepts_iff (k := 0) (m := 0) (fun _ => none) (fun _ => none)
    ⟨0, 0⟩ fun i => !p i).mpr ⟨nofun, nofun⟩

/-- Emit the polarities for the requested word and layer. The wire query selects the
routing segment and its return edge. A gate is evaluated at the supplied gate layer. -/
def wrappedDeBruijnCopyChainClausePolarities (q : WrappedDeBruijnCopyChainWireQuery)
    (gateLayer : ℕ) : List (BitString 3) :=
  let wire := wrappedDeBruijnCopyChainWireBit q.inputs q.gates q.steps q.stage q.word
  let gateRow := if q.stage = gateLayer then
    wrappedDeBruijnCopyChainGateRow q.inputs q.gates q.word
  else none
  copyChainLocalPolarities wire gateRow

private theorem copyChainLocalPolarities_query (q : WrappedDeBruijnCopyChainWireQuery)
    (gateLayer : ℕ) :
    wrappedDeBruijnCopyChainClausePolarities q gateLayer =
      wrappedDeBruijnClausePolarities (copyChainAcceptsBits q gateLayer) := by
  unfold wrappedDeBruijnCopyChainClausePolarities
  rw [copyChainLocalPolarities_eq]
  congr 1
  funext colors
  by_cases h : q.stage = gateLayer <;> simp [copyChainAcceptsBits, h]

/-- The eight local color tests and the resulting clause polarities take native polynomial time
in the wire query and the unary gate layer. -/
theorem computableInPolyTime_wrappedDeBruijnCopyChainClausePolarities :
    ComputableInPolyTime (fun p => wrappedDeBruijnCopyChainClausePolarities p.1 p.2)
      (encProd encWrappedDeBruijnCopyChainWireQuery encUnary) (encList (encPi encBool)) := by
  simpa only [copyChainLocalPolarities_query] using
    computableInPolyTime_wrappedDeBruijnClausePolarities computableInPolyTime_copyChainAcceptsBits

private theorem copyChainAcceptsBits_of_vertex {m : ℕ}
    (inputs : ℕ) (gates : List (Op × List ℕ))
    (v : WrappedDeBruijnVertex (wrappedDeBruijnCopyChainWidth inputs gates.length + 1) m)
    (colors : BitString 3) :
    copyChainAcceptsBits ⟨inputs, gates, m - 1, v.layer.val, BitString.zmodToBits v.word⟩ m colors =
      wrappedDeBruijnLocalAccepts (wrappedDeBruijnCopyChainWire inputs gates v)
        ((wrappedDeBruijnCopyChainGate inputs gates v).map (fun f => f (colors 1) (colors 2)))
        colors := by
  by_cases h : v.layer.val = m <;>
    simp [copyChainAcceptsBits, wrappedDeBruijnCopyChainWire, wrappedDeBruijnCopyChainGate,
      Fin.ext_iff, h, Option.map_map, Function.comp_def]

/-- At a serialized vertex, the local emitter forbids precisely the color triples
that violate the compiled wire or gate condition. -/
theorem mem_wrappedDeBruijnCopyChainClausePolarities_iff {m : ℕ}
    (inputs : ℕ) (gates : List (Op × List ℕ))
    (v : WrappedDeBruijnVertex (wrappedDeBruijnCopyChainWidth inputs gates.length + 1) m)
    (colors : BitString 3) :
    (fun i => !colors i) ∈ wrappedDeBruijnCopyChainClausePolarities
      ⟨inputs, gates, m - 1, v.layer.val, BitString.zmodToBits v.word⟩ m ↔
      ¬wrappedDeBruijnCopyChainAccepts inputs gates m v colors := by
  rw [copyChainLocalPolarities_query, mem_wrappedDeBruijnClausePolarities_iff, Bool.eq_false_iff,
    copyChainAcceptsBits_of_vertex]
  exact not_congr (wrappedDeBruijnLocalAccepts_iff _ _ _ _)

/-- Put the copy-chain gates on the last layer and connect every occupied pin
to its supplier using the compiled permutation table. -/
@[expose] def wrappedDeBruijnCopyChainColoring (inputs : ℕ) (gates : List (Op × List ℕ))
    (m : ℕ) : WrappedDeBruijnColoringInstance Bool :=
  ⟨wrappedDeBruijnCopyChainWidth inputs gates.length + 1, m,
    wrappedDeBruijnCopyChainAccepts inputs gates m⟩

/-- The compiled coloring extends exactly the copy-chain gate assignments.
The clock allows the full routing schedule and leaves one layer for gates. -/
theorem exists_color_wrappedDeBruijnCopyChainColoring_iff {m : ℕ}
    (inputs : ℕ) (gates : List (Op × List ℕ))
    (hargs : ∀ gate ∈ gates, ∀ j ∈ gate.2, j < inputs + gates.length)
    (hclock : (wrappedDeBruijnCopyChainWidth inputs gates.length + 2) ^ 2 + 1 ≤ m) :
    let width := wrappedDeBruijnCopyChainWidth inputs gates.length
    let index := BitString.zmodEquivFin width
    let rows := copyChainGateRows inputs gates
    let gate := copyChainWordGate index inputs rows
    let supply := copyChainWordSupply index inputs gates hargs
      (wrappedDeBruijnCopyChainWidth_spec inputs gates.length).1
    ∀ val : (Fin width → ZMod 2) → Bool,
      (∃ color : WrappedDeBruijnVertex (width + 1) m → Bool,
        (∀ g, color ⟨wrappedDeBruijnGateWord width g, Fin.last m⟩ = val g) ∧
          ∀ v, (wrappedDeBruijnCopyChainColoring inputs gates m).Valid color v) ↔
        ∀ g f (hf : gate g = some f),
          val g = f (val (supply (⟨g, congrArg Option.isSome hf⟩, 0)).1)
            (val (supply (⟨g, congrArg Option.isSome hf⟩, 1)).1) := by
  intro width index rows gate supply val
  let d := m - 1
  let srcWord := copyChainSourceWord gate
  let src (p : {g // (gate g).isSome} × ZMod 2) : WrappedDeBruijnVertex (width + 1) m :=
    ⟨srcWord p, 0⟩
  let sources := wrappedDeBruijnCopyChainSources width inputs rows
  let switches := wrappedDeBruijnRoutingTables (width + 2) d
    (wrappedDeBruijnCopyChainCircuitTable inputs gates)
  let dir := wrappedDeBruijnTableSwitch (BitString.zmodEquivFin (width + 2))
    switches (0 : Fin (m + 1))
  let wire := wrappedDeBruijnCopyChainWire (m := m) inputs gates
  let path (p : ({g // (gate g).isSome} × ZMod 2) × Fin (d + 1)) :=
    wrappedDeBruijnRoute dir (src p.1) p.2.val
  have hroom := (wrappedDeBruijnCopyChainWidth_spec inputs gates.length).1
  obtain ⟨π, hlen, hlookup, hports⟩ :=
    wrappedDeBruijnCopyChainTable_spec inputs gates hargs hroom
  have hroute := wrappedDeBruijnRoute_rotateTable _ π (0 : Fin (m + 1)) d
    (Nat.le_sub_of_add_le hclock) (by omega) hlen hlookup
  have hend (p) : path (p, Fin.last d) =
      ⟨wrappedDeBruijnGateOutputWord width (supply p), Fin.ofNat _ d⟩ :=
    WrappedDeBruijnVertex.ext ((hroute.1 _).trans (hports p.1.val p.1.property p.2))
      (by simpa only [path, src, Fin.val_last, zero_add] using
        wrappedDeBruijnRoute_layer dir (src p) d)
  have hPathInj : Function.Injective path :=
    wrappedDeBruijnRoute_injective_prod (Nat.sub_le _ _) (fun _ _ => rfl)
      (fun s hs => (hroute.2 s hs).comp srcWord.injective)
  have hLayer (p) (s : Fin (d + 1)) : (path (p, s)).layer.val = s.val :=
    val_wrappedDeBruijnRoute_layer_of_zero dir (src p) rfl
      ((Nat.le_of_lt_succ s.isLt).trans (Nat.sub_le _ _))
  simp only [wrappedDeBruijnCopyChainColoring, WrappedDeBruijnColoringInstance.Valid,
    wrappedDeBruijnCopyChainAccepts]
  rw [wrappedDeBruijnCopyChainGate_eq (m := m) inputs gates]
  refine wrappedDeBruijnWireGateInstance_gatePorts_iff gate supply (by omega) dir wire
    hend hPathInj (fun v b => ?_) val
  by_cases hv : v.layer.val = d
  · have hwire : wire v =
        copyChainReturnWire (wrappedDeBruijnCopyChainPairs width inputs rows) v.word := by
      simp [wire, wrappedDeBruijnCopyChainWire, wrappedDeBruijnCopyChainWireBit_apply, hv, d,
        copyChainReturnWire, copyChainReturnWireBits, width, rows]
    rw [hwire, copyChainReturnWire_eq_some_iff inputs gates hargs hroom]
    refine ⟨fun ⟨p, hp, hb⟩ => ⟨(p, Fin.last d), (hend p).trans
      (WrappedDeBruijnVertex.ext hp (Fin.ext ((Nat.mod_eq_of_lt (by omega)).trans hv.symm))),
      by simpa [d] using hb.symm⟩, ?_⟩
    rintro ⟨⟨p, s⟩, hp, hb⟩
    obtain rfl : s = Fin.last d := Fin.ext ((hLayer p s).symm.trans
      ((congrArg (Fin.val ∘ WrappedDeBruijnVertex.layer) hp).trans hv))
    exact ⟨p, congrArg WrappedDeBruijnVertex.word ((hend p).symm.trans hp),
      by simpa [d] using hb.symm⟩
  · have hselected := wrappedDeBruijnSelectedWire_eq_some_iff switches sources 0 d (by omega) v b
    dsimp only at hselected
    have hwire : wire v = wrappedDeBruijnSelectedWire switches sources 0 d v := by
      dsimp only [wire, wrappedDeBruijnCopyChainWire]
      rw [wrappedDeBruijnCopyChainWireBit_apply, ite_eq_right hv]
      exact wrappedDeBruijnCopyChainSegmentWire_eq inputs gates d v
    rw [hwire, hselected]
    have hsource := mem_copyChainSourceWord_iff inputs gates hargs hroom
    refine ⟨fun ⟨⟨w, hw, s, hs, hp⟩, hb⟩ => ?_, fun ⟨⟨p, s⟩, hp, hb⟩ => ?_⟩
    · obtain ⟨p, rfl⟩ := (hsource w).mp hw
      exact ⟨(p, ⟨s, by omega⟩), hp, (ite_eq_left hs).trans ((congrArg dir hp).trans hb.symm)⟩
    · have hstep : v.layer.val = s.val :=
        (congrArg (Fin.val ∘ WrappedDeBruijnVertex.layer) hp).symm.trans (hLayer p s)
      have hs : s.val < d := by
        have := s.isLt
        omega
      exact ⟨⟨srcWord p, (hsource _).mpr ⟨p, rfl⟩, s.val, hs, hp⟩,
        hb.symm.trans ((ite_eq_left hs).trans (congrArg dir hp))⟩

/-- A valuation of the original wires extends to the compiled coloring exactly
when it is the Boolean program trace at its input values. -/
theorem exists_color_wrappedDeBruijnCopyChainProgram_iff {n k m : ℕ}
    (p : Program signature n k)
    (hclock : (wrappedDeBruijnCopyChainWidth n p.code.length + 2) ^ 2 + 1 ≤ m)
    (v : Wire n k → Bool) :
    let width := wrappedDeBruijnCopyChainWidth n p.code.length
    let index := BitString.zmodEquivFin width
    let room := p.copyChainWordRoom (wrappedDeBruijnCopyChainWidth_spec n p.code.length).1
    let word (i : Wire n k) := index.symm ((Wire.equivFin n k i).castLE room)
    (∃ color : WrappedDeBruijnVertex (width + 1) m → Bool,
      (∀ i, color ⟨wrappedDeBruijnGateWord width (word i), Fin.last m⟩ = v i) ∧
        ∀ q, (wrappedDeBruijnCopyChainColoring n p.code m).Valid color q) ↔
      v = p.trace interpretation (fun i => v (.input i)) := by
  intro width index room word
  have hc := exists_color_wrappedDeBruijnCopyChainColoring_iff n p.code p.code_arguments_lt hclock
  have ht := p.exists_copyChainWordValuation_iff index
    (wrappedDeBruijnCopyChainWidth_spec n p.code.length).1 v
  exact ⟨fun ⟨color, hlabels, hvalid⟩ =>
      ht.mp ⟨fun w => color ⟨wrappedDeBruijnGateWord width w, Fin.last m⟩, hlabels,
        (hc _).mp ⟨color, fun _ => rfl, hvalid⟩⟩,
    fun htrace =>
      let ⟨val, hlabels, hgates⟩ := ht.mpr htrace
      let ⟨color, hcolor, hvalid⟩ := (hc val).mpr hgates
      ⟨color, fun i => (hcolor (word i)).trans (hlabels i), hvalid⟩⟩

private def copyChainClauseVertices (k m : ℕ) : List (WrappedDeBruijnVertex k m) :=
  List.ofFn fun i : Fin (2 ^ (k + 1) * (m + 1)) =>
    let vertex := finProdFinEquiv.symm i
    ⟨(BitString.zmodEquivFin (k + 1)).symm vertex.1, vertex.2⟩

private theorem mem_copyChainClauseVertices {k m : ℕ} (v : WrappedDeBruijnVertex k m) :
    v ∈ copyChainClauseVertices k m :=
  List.mem_ofFn.mpr ⟨finProdFinEquiv ((BitString.zmodEquivFin (k + 1)) v.word, v.layer), by simp⟩

/-- Compile the copy-chain wires and gates to successor-supported clauses. Require the
last-layer color of the designated label to be true. The label is read modulo `2 ^ width`.
Vertices are listed in word-index order, with layers varying within each word. -/
def wrappedDeBruijnCopyChainClauses (inputs : ℕ) (gates : List (Op × List ℕ)) (output m : ℕ) :
    List (WrappedDeBruijnClause (wrappedDeBruijnCopyChainWidth inputs gates.length + 1) m) :=
  let width := wrappedDeBruijnCopyChainWidth inputs gates.length
  let index := BitString.zmodEquivFin width
  let word := index.symm (Fin.ofNat _ output)
  let out := ⟨wrappedDeBruijnGateWord width word, Fin.last m⟩
  wrappedDeBruijnWireGateClausesWithOutput (copyChainClauseVertices (width + 1) m)
    (wrappedDeBruijnCopyChainWire inputs gates) (wrappedDeBruijnCopyChainGate inputs gates) out

/-- The code and output label of a copy-chain circuit and the depth of its wrapped graph. -/
structure WrappedDeBruijnCopyChainClauseInput where
  /-- The number of original inputs. -/
  inputs : ℕ
  /-- The gates, in order, with their input wire labels. -/
  gates : List (Op × List ℕ)
  /-- The label required to be true on the final layer. -/
  output : ℕ
  /-- The final layer of the graph. -/
  depth : ℕ

/-- Frame the unary input count, gate code, binary output label, and unary depth in order. -/
enc_structure encWrappedDeBruijnCopyChainClauseInput : WrappedDeBruijnCopyChainClauseInput where
  inputs : encUnary, gates : (encList encGate), output : encNat, depth : encUnary

private def copyChainEncodedAnchors (wordWidth depth : ℕ) : List (List Bool × ℕ) :=
  (BitString.enumList wordWidth).flatMap fun word => (List.range (depth + 1)).map (word, ·)

private def copyChainOutputWord (width label : ℕ) : List Bool :=
  false :: (BitString.lowBits width label ++ [false])

private def copyChainAttachPolarities (anchor : List Bool × ℕ) (polarities : List (BitString 3)) :
    List WrappedDeBruijnEncodedClause :=
  polarities.map fun p => ⟨anchor.1, anchor.2, p⟩

/-- Compile encoded successor-triple clauses in word-index order, varying the layer inside
each word, then require the designated output label on the last layer. -/
def wrappedDeBruijnCopyChainEncodedClauses (q : WrappedDeBruijnCopyChainClauseInput) :
    List WrappedDeBruijnEncodedClause :=
  let width := wrappedDeBruijnCopyChainWidth q.inputs q.gates.length
  let rows := copyChainGateRows q.inputs q.gates
  let pairs := wrappedDeBruijnCopyChainPairs width q.inputs rows
  let steps := q.depth - 1
  let (switches, routeLayers) := if 0 < steps then
    let switches := wrappedDeBruijnRoutingTables (width + 2) steps
      (wrappedDeBruijnCopyChainTable width q.inputs rows)
    let sources := (wrappedDeBruijnCopyChainSources width q.inputs rows).map BitString.zmodToBits
    (switches, wrappedDeBruijnTableRouteLayers switches sources steps)
  else ([], #[])
  let localClauses := (copyChainEncodedAnchors (width + 2) q.depth).flatMap fun anchor =>
    let wire := if anchor.2 = steps then
      if anchor.1.length = width + 2 then copyChainReturnWireBits pairs anchor.1 else none
    else wrappedDeBruijnTableLayerWire switches routeLayers steps anchor.2 anchor.1
    let gateRow := if anchor.2 = q.depth then
      copyChainGateRowWith q.inputs width rows anchor.1
    else none
    copyChainAttachPolarities anchor (copyChainLocalPolarities wire gateRow)
  localClauses ++ copyChainAttachPolarities (copyChainOutputWord width q.output, q.depth)
    (wrappedDeBruijnClausePolarities fun c => c 0)

private theorem copyChainEncodedAnchors_eq (k m : ℕ) :
    copyChainEncodedAnchors (k + 1) m =
      (copyChainClauseVertices k m).map (fun v => (BitString.zmodToBits v.word, v.layer.val)) := by
  rw [copyChainEncodedAnchors, copyChainClauseVertices, List.map_ofFn, Function.comp_def,
    ← List.flatMap_ofFn_prod (fun w (l : Fin (m + 1)) =>
      (BitString.zmodToBits ((BitString.zmodEquivFin (k + 1)).symm w), l.val)),
    BitString.enumList_eq_ofFn, List.ofFn_eq_map, List.flatMap_map]
  congr 1
  funext j
  rw [List.map_range_eq_ofFn, BitString.zmodToBits_zmodEquivFin_symm,
    BitString.lowBits_eq_ofFn_equivFin_symm]

private theorem wrappedDeBruijnCopyChainEncodedClauses_eq_spec
    (q : WrappedDeBruijnCopyChainClauseInput) :
    wrappedDeBruijnCopyChainEncodedClauses q =
      let width := wrappedDeBruijnCopyChainWidth q.inputs q.gates.length
      ((copyChainEncodedAnchors (width + 2) q.depth).flatMap fun anchor =>
        copyChainAttachPolarities anchor
          (wrappedDeBruijnCopyChainClausePolarities
            ⟨q.inputs, q.gates, q.depth - 1, anchor.2, anchor.1⟩ q.depth)) ++
      copyChainAttachPolarities (copyChainOutputWord width q.output, q.depth)
        (wrappedDeBruijnClausePolarities fun c => c 0) := by
  unfold wrappedDeBruijnCopyChainEncodedClauses
  dsimp only
  congr 1
  refine List.flatMap_congr fun anchor _ => congrArg (copyChainAttachPolarities anchor) ?_
  unfold wrappedDeBruijnCopyChainClausePolarities
  congr 1
  rw [wrappedDeBruijnCopyChainWireBit_apply]
  by_cases hstep : anchor.2 = q.depth - 1
  · simp [hstep, copyChainReturnWireBits]
  · simp only [hstep, ↓reduceIte, wrappedDeBruijnCopyChainSegmentWire,
      wrappedDeBruijnCopyChainCircuitTable]
    by_cases hpos : 0 < q.depth - 1
    · simp only [hpos, ↓reduceIte, wrappedDeBruijnTableLayerWire_eq]
    · simp only [show q.depth - 1 = 0 by omega,
        wrappedDeBruijnTableLayerWire_zero, wrappedDeBruijnTableWire_zero]

private theorem copyChainOutputWord_eq (width label : ℕ) :
    copyChainOutputWord width label =
      BitString.zmodToBits
        (wrappedDeBruijnGateWord width
          ((BitString.zmodEquivFin width).symm (Fin.ofNat _ label))) := by
  let word := (BitString.zmodEquivFin width).symm (Fin.ofNat (2 ^ width) label)
  rw [copyChainOutputWord, BitString.zmodToBits_splitEnds, tail_init_wrappedDeBruijnGateWord,
    BitString.zmodToBits_zmodEquivFin_symm, Fin.val_ofNat, BitString.lowBits_mod_two_pow]
  change false :: (BitString.lowBits width label ++ [false]) =
    BitString.bitEquiv ((Fin.snoc (Fin.cons 0 word) 0 : Fin (width + 2) → ZMod 2) 0) ::
      (BitString.lowBits width label ++
        [BitString.bitEquiv ((Fin.snoc (Fin.cons 0 word) 0 : Fin (width + 2) → ZMod 2)
          (Fin.last (width + 1)))])
  simp [show (0 : Bool) = false from rfl]

/-- Encoding the typed clause list gives exactly the native compiler's list, in the
same order and with the same output clauses. -/
theorem wrappedDeBruijnCopyChainEncodedClauses_eq (q : WrappedDeBruijnCopyChainClauseInput) :
    wrappedDeBruijnCopyChainEncodedClauses q =
      (wrappedDeBruijnCopyChainClauses q.inputs q.gates q.output q.depth).map
        wrappedDeBruijnEncodedClauseOf := by
  rw [wrappedDeBruijnCopyChainEncodedClauses_eq_spec]
  unfold wrappedDeBruijnCopyChainClauses
  dsimp only
  rw [copyChainEncodedAnchors_eq (wrappedDeBruijnCopyChainWidth q.inputs q.gates.length + 1),
    copyChainOutputWord_eq, wrappedDeBruijnWireGateClausesWithOutput_apply]
  simp only [List.map_append, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]
  congr 1
  refine List.flatMap_congr fun v _ => ?_
  simp only [copyChainAttachPolarities, copyChainLocalPolarities_query,
    funext (copyChainAcceptsBits_of_vertex q.inputs q.gates v)]
  rfl

/-- Emit the full encoded clause list in native polynomial time from the unary input count,
gate code, binary designated label and unary depth. -/
theorem computableInPolyTime_wrappedDeBruijnCopyChainEncodedClauses :
    ComputableInPolyTime wrappedDeBruijnCopyChainEncodedClauses
      encWrappedDeBruijnCopyChainClauseInput (encList WrappedDeBruijnEncodedClause.enc) := by
  have := computableInPolyTime_wrappedDeBruijnCopyChainWidth
  have := computableInPolyTime_wrappedDeBruijnCopyChainClausePolarities
  have := computableInPolyTime_wrappedDeBruijnCopyChainCapacity
  have hmkClause : ComputableInPolyTime (fun p : (List Bool × ℕ) × BitString 3 =>
      WrappedDeBruijnEncodedClause.mk p.1.1 p.1.2 p.2)
      (encProd (encProd encBits encUnary) (encPi encBool)) WrappedDeBruijnEncodedClause.enc :=
    WrappedDeBruijnEncodedClause.enc_mk_polyTime (by polytime) (by polytime) (by polytime)
  have hattach : ComputableInPolyTime (fun p => copyChainAttachPolarities p.1 p.2)
      (encProd (encProd encBits encUnary) (encList (encPi encBool)))
      (encList WrappedDeBruijnEncodedClause.enc) := by
    polytime [copyChainAttachPolarities]
  have hwords : ComputableInPolyTime (fun q : WrappedDeBruijnCopyChainClauseInput =>
      BitString.enumList (wrappedDeBruijnCopyChainWidth q.inputs q.gates.length + 2))
      encWrappedDeBruijnCopyChainClauseInput (encList encBits) :=
    bitsEnumList_of_polyBounded (by polytime) (by
      have hcap : ComputableInPolyTime (fun q : WrappedDeBruijnCopyChainClauseInput =>
          2 ^ (wrappedDeBruijnCopyChainWidth q.inputs q.gates.length + 2))
          encWrappedDeBruijnCopyChainClauseInput encUnary := by polytime
      simpa only [encUnary_apply, List.length_replicate] using hcap.polyBounded_length)
  have hmkQuery : ComputableInPolyTime
      (fun p : WrappedDeBruijnCopyChainClauseInput × (List Bool × ℕ) =>
        WrappedDeBruijnCopyChainWireQuery.mk p.1.inputs p.1.gates (p.1.depth - 1) p.2.2 p.2.1)
      (encProd encWrappedDeBruijnCopyChainClauseInput (encProd encBits encUnary))
      encWrappedDeBruijnCopyChainWireQuery :=
    encWrappedDeBruijnCopyChainWireQuery_mk_polyTime
      (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
  rw [funext wrappedDeBruijnCopyChainEncodedClauses_eq_spec]
  polytime [copyChainEncodedAnchors, copyChainOutputWord]

/-- Compiling a copy-chain program uses at most eight clauses per vertex plus eight for
the output. -/
theorem length_wrappedDeBruijnCopyChainClauses_le (inputs : ℕ) (gates : List (Op × List ℕ))
    (output m : ℕ) :
    let width := wrappedDeBruijnCopyChainWidth inputs gates.length
    (wrappedDeBruijnCopyChainClauses inputs gates output m).length ≤
      (Fintype.card (WrappedDeBruijnVertex (width + 1) m) + 1) * 8 := by
  intro width
  exact (length_wrappedDeBruijnWireGateClausesWithOutput_le _ _ _ _).trans_eq
    (by simp [copyChainClauseVertices, width])

/-- With enough routing layers, the compiled clauses are satisfiable exactly when the
program makes its designated wire true on some input. -/
theorem satisfiable_wrappedDeBruijnCopyChainClauses_iff {n k m : ℕ} (p : Program signature n k)
    (output : Wire n k)
    (hclock : (wrappedDeBruijnCopyChainWidth n p.code.length + 2) ^ 2 + 1 ≤ m) :
    (wrappedDeBruijnCNFOfClauses
      (wrappedDeBruijnCopyChainClauses n p.code output.toNat m)).Satisfiable ↔
      ∃ x : BitString n, p.trace interpretation x output = true := by
  let width := wrappedDeBruijnCopyChainWidth n p.code.length
  let room := p.copyChainWordRoom (wrappedDeBruijnCopyChainWidth_spec n p.code.length).1
  let label (i : Wire n k) : WrappedDeBruijnVertex (width + 1) m :=
    ⟨wrappedDeBruijnGateWord width
      ((BitString.zmodEquivFin width).symm ((Wire.equivFin n k i).castLE room)), Fin.last m⟩
  have heval (color : WrappedDeBruijnVertex (width + 1) m → Bool) :
      (wrappedDeBruijnCNFOfClauses
        (wrappedDeBruijnCopyChainClauses n p.code output.toNat m)).eval color = true ↔
        (∀ v, (wrappedDeBruijnCopyChainColoring n p.code m).Valid color v) ∧
          color (label output) = true := by
    unfold wrappedDeBruijnCopyChainClauses label
    rw [eval_wrappedDeBruijnWireGateClausesWithOutput_iff,
      show Fin.ofNat (2 ^ width) output.toNat = (Wire.equivFin n k output).castLE room from
        Fin.ext (Nat.mod_eq_of_lt (output.toNat_lt.trans_le room))]
    simp only [mem_copyChainClauseVertices, true_implies]
    rfl
  exact ⟨fun ⟨color, hcolor⟩ =>
      let ⟨hvalid, hout⟩ := (heval color).mp hcolor
      let htrace := (exists_color_wrappedDeBruijnCopyChainProgram_iff p hclock (color ∘ label)).mp
        ⟨color, fun _ => rfl, hvalid⟩
      ⟨fun i => color (label (.input i)), (congrFun htrace output).symm.trans hout⟩,
    fun ⟨x, hx⟩ =>
      let ⟨color, hlabels, hvalid⟩ := (exists_color_wrappedDeBruijnCopyChainProgram_iff
        p hclock (p.trace interpretation x)).mpr (by simp only [Program.trace_input])
      ⟨color, (heval color).mpr ⟨hvalid, (hlabels output).trans hx⟩⟩⟩

/-- At its minimum clock, a compiled constant program is satisfiable for `true` and
unsatisfiable for `false` when its only gate is the designated output. -/
private example (b : Bool) :
    let p : Program signature 0 1 := Program.empty.gate ⟨.const b, Fin.elim0⟩
    (wrappedDeBruijnCNFOfClauses (wrappedDeBruijnCopyChainClauses 0 p.code 0 26)).Satisfiable ↔
      b = true := by
  intro p
  have hclock : (wrappedDeBruijnCopyChainWidth 0 p.code.length + 2) ^ 2 + 1 ≤ 26 := by
    rw [p.length_code]
    decide
  have hsat := satisfiable_wrappedDeBruijnCopyChainClauses_iff p (.gate 0) hclock
  simp only [Wire.toNat_gate, Nat.zero_add, Fin.val_zero] at hsat
  exact hsat.trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨Fin.elim0, h⟩⟩

/-- With inputs `true` and `false`, the compiled AND circuit admits the false
output and rejects the true output at the minimum routing clock. -/
private example :
    let p : Program signature 2 1 := Program.empty.gate ⟨.and, fun i => .input i⟩
    let width := wrappedDeBruijnCopyChainWidth 2 p.code.length
    let room := p.copyChainWordRoom (wrappedDeBruijnCopyChainWidth_spec 2 p.code.length).1
    let word (i : Wire 2 1) :=
      (BitString.zmodEquivFin width).symm ((Wire.equivFin 2 1 i).castLE room)
    let input (i : Fin 2) := decide (i = 0)
    let admits (out : Bool) := ∃ color : WrappedDeBruijnVertex (width + 1) 26 → Bool,
      (∀ i, color ⟨wrappedDeBruijnGateWord width (word i), Fin.last 26⟩ =
        Wire.elim input (fun _ => out) i) ∧
      ∀ q, (wrappedDeBruijnCopyChainColoring 2 p.code 26).Valid color q
    admits false ∧ ¬ admits true := by
  intro p width room word input admits
  have hclock : (wrappedDeBruijnCopyChainWidth 2 p.code.length + 2) ^ 2 + 1 ≤ 26 := by
    rw [p.length_code]
    decide
  have he (out : Bool) : admits out ↔
      (Wire.elim input (fun _ => out) : Wire 2 1 → Bool) = p.trace interpretation input :=
    exists_color_wrappedDeBruijnCopyChainProgram_iff p hclock _
  refine ⟨(he false).mpr ?_, fun h => Bool.false_ne_true
    (congrFun ((he true).mp h) (.gate 0)).symm⟩
  funext i
  cases i with
  | input j => rfl
  | gate j =>
    have hj := Fin.eq_zero j
    subst j
    rfl

/-- A supplying port with the high bit set returns along edge one.
The adjacent word is absent from the port table. -/
private example :
    let index := BitString.zmodEquivFin 5
    copyChainReturnWire (width := 3) [(12, 18)] (index.symm 18) = some 1 ∧
      copyChainReturnWire (width := 3) [(12, 18)] (index.symm 19) = none := by decide

/-- The return lookup rejects an empty bit list rather than reading it as the zero word. -/
private example :
    wrappedDeBruijnCopyChainWireBit 1 [(.and, [0, 0])] 25 25 [] = none := by
  simp [wrappedDeBruijnCopyChainWireBit_apply]

end Cslib.PCP
