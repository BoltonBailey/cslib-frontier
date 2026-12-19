/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PairSweepCircuit
public import CslibFrontier.Computability.WordRAM.Trace.CheckerPins
public import CslibFrontier.Computability.Circuit.WireNumber

/-!
# The native graph pairs and literal tables evaluate the original circuit

The two emitted pairs for each consumer carry the source bit through its junction
to the receiving argument or designated output. The local gate truth tables then
force the original circuit's unique evaluation on its pinned inputs.

This proves soundness. Constructing a satisfying labelling is a separate step.

## Main definitions

* `PairRelations` and `JunctionRelations` express local bit equalities.
* `CircuitChecks` bundles the local checks and input pins.

## Main results

* `junctions_of_checker` recovers the junction equalities from the literal table.
* `receiving_value` and `circuit_receiving_value` identify the source of each received bit.
* `CircuitChecks.wire_eq` and `CircuitChecks.output_eq` recover the trace and outputs.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open Circuits Circuits.Boolean Jobs.CheckerPins

/-- The bit at either end of each emitted pair is the same. -/
@[expose] def PairRelations (L : Layout) (m : ℕ → ℕ) (bits : ℕ → Bool) : Prop :=
  ∀ i : Fin L.count, bits (pairWords L m i.val 0) = bits (pairWords L m i.val 1) ∧
    bits (pairWords L m i.val 2) = bits (pairWords L m i.val 3)

/-- The three incidence bits at every native fan-out junction agree. -/
@[expose] def JunctionRelations (L : Layout) (bits : ℕ → Bool) : Prop :=
  ∀ i : Fin L.count,
    let a := 3 * (L.wireCount + i.val)
    bits a = bits (a + 1) ∧ bits a = bits (a + 2)

/-- At any sweep prefix, the current upstream port still carries the original wire bit. -/
theorem junctions_copy (L : Layout) (m : ℕ → ℕ) (bits : ℕ → Bool)
    (hp : PairRelations L m bits) (hj : JunctionRelations L bits) (wire k : ℕ)
    (hk : k ≤ L.count) : bits (upstream L m wire k) = bits (3 * wire + 2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases h : m (L.useBase + 2 * k) = wire
    · have hf := hp ⟨k, by omega⟩
      have hg := hj ⟨k, by omega⟩
      grind
    · grind

/-- The two pairs of every consumer, together with the local junction check, carry exactly
the original source bit all the way to the actual receiving port. -/
theorem receiving_value (L : Layout) (m : ℕ → ℕ) (bits : ℕ → Bool)
    (hp : PairRelations L m bits) (hj : JunctionRelations L bits) (i : Fin L.count) :
    bits (m (L.useBase + 2 * i.val + 1)) =
      bits (3 * m (L.useBase + 2 * i.val) + 2) := by
  have := hp i
  have := hj i
  have := junctions_copy L m bits hp hj (m (L.useBase + 2 * i.val)) i.val i.isLt.le
  grind

/-- The literal packed checker table for a junction enforces the feed, deliver and
onward equalities needed by the emitted graph. -/
theorem junctions_of_checker (L : Layout) (bits : ℕ → Bool)
    (h : ∀ i : Fin L.count,
      Kind.junction.test (fun j => bits (3 * (L.wireCount + i.val) + j.val)) = true) :
    JunctionRelations L bits :=
  fun i => by simpa using h i

/-- The physical graph delivers every actual argument and public output wire to its designated
receiving vertex. This statement is independent of the ordering of consumers. -/
theorem circuit_receiving_value {n o : ℕ} (c : Circuit signature n o)
    (L : Layout) (order : Fin L.count ≃ CircuitConsumer c) (rest : ℕ → ℕ)
    (bits : ℕ → Bool)
    (hp : PairRelations L (circuitConsumerMemory c L order rest) bits)
    (hj : JunctionRelations L bits) (a : CircuitConsumer c) :
    bits (circuitOwner c a) = bits (3 * circuitWire c a + 2) := by
  simpa only [circuitConsumerMemory_wire, circuitConsumerMemory_owner, Equiv.apply_symm_apply] using
    receiving_value L _ bits hp hj (order.symm a)

/-- The matched pairs and local checks force every source wire to carry its circuit trace bit. -/
private theorem circuit_wire_value {n o : ℕ} (c : Circuit signature n o)
    (L : Layout) (order : Fin L.count ≃ CircuitConsumer c) (rest : ℕ → ℕ)
    (bits : ℕ → Bool)
    (hp : PairRelations L (circuitConsumerMemory c L order rest) bits)
    (hj : JunctionRelations L bits)
    (hin : ∀ i : Fin n, Kind.copyOutput.test (fun j => bits (3 * i.val + j.val)) = true)
    (hgate : ∀ g : Fin c.size, (Kind.gate (c.program.lines g).op).test
      (fun j => bits (3 * (n + g.val) + j.val)) = true)
    (wire : Wire n c.size) :
    bits (3 * wire.toNat + 2) =
      c.program.trace interpretation (fun i => bits (3 * i.val)) wire := by
  let v (wire : Wire n c.size) : Bool := bits (3 * wire.toNat + 2)
  have htrace : v = c.program.trace interpretation (fun i => bits (3 * i.val)) :=
    Program.eq_trace_of_forall_gate
      (fun i => by
        have h : bits (3 * i.val) = bits (3 * i.val + 2) := by simpa using hin i
        exact h.symm)
      (fun g => by
        have h := hgate g
        simp only [test_gate, Fin.val_two, beq_iff_eq] at h
        exact h.symm.trans (congrArg (interpretation (c.program.lines g).op) <| funext fun a =>
          circuit_receiving_value c L order rest bits hp hj (.inl ⟨g, a⟩)))
  exact congrFun htrace wire

/-- The selected graph checks for a fixed input include the emitted matching, the expected
external pins, copies through input and junction vertices, and every gate's literal table. -/
structure CircuitChecks {n o : ℕ} (c : Circuit signature n o) (L : Layout)
    (order : Fin L.count ≃ CircuitConsumer c) (rest : ℕ → ℕ)
    (input : BitString n) (bits : ℕ → Bool) : Prop where
  /-- Both endpoints of each emitted pair receive a common bit. -/
  pairs : PairRelations L (circuitConsumerMemory c L order rest) bits
  /-- Each graph junction enforces its three-port equality. -/
  junctions : JunctionRelations L bits
  /-- The externally imposed inputs are the circuit's input bits. -/
  pinned : ∀ i : Fin n, bits (3 * i.val) = input i
  /-- The input record copies its exterior pin to its outgoing slot. -/
  inputs : ∀ i : Fin n, Kind.copyOutput.test (fun j => bits (3 * i.val + j.val)) = true
  /-- Every gate record consults its De Morgan truth table. -/
  gates : ∀ g : Fin c.size, (Kind.gate (c.program.lines g).op).test
    (fun j => bits (3 * (n + g.val) + j.val)) = true

/-- Any accepted labelling places the exact circuit trace on the original wire output ports. -/
theorem CircuitChecks.wire_eq {n o : ℕ} {c : Circuit signature n o} {L : Layout}
    {order : Fin L.count ≃ CircuitConsumer c} {rest : ℕ → ℕ}
    {input : BitString n} {bits : ℕ → Bool} (h : CircuitChecks c L order rest input bits)
    (wire : Wire n c.size) :
    bits (3 * wire.toNat + 2) = c.program.trace interpretation input wire := by
  rw [circuit_wire_value c L order rest bits h.pairs h.junctions h.inputs h.gates,
    funext h.pinned]

/-- Any accepted labelling supplies exactly the evaluated circuit's physical output bits. -/
theorem CircuitChecks.output_eq {n o : ℕ} {c : Circuit signature n o} {L : Layout}
    {order : Fin L.count ≃ CircuitConsumer c} {rest : ℕ → ℕ}
    {input : BitString n} {bits : ℕ → Bool} (h : CircuitChecks c L order rest input bits)
    (out : Fin o) :
    bits (circuitOwner c (.inr out)) = c.eval interpretation input out :=
  (circuit_receiving_value c L order rest bits h.pairs h.junctions (.inr out)).trans
    (h.wire_eq (c.outputs out))

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
