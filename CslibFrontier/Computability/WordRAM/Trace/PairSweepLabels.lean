/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PairSweepSemantics
import Mathlib.Tactic.FinCases

/-!
# The generated public graph has exactly one matched labelling for fixed inputs

The actual circuit trace gives canonical labels to the emitted gate and junction
ports. The local checks force every used wire to carry that value, so the
bits on matched ports are uniquely determined. This leaves unmatched ports unconstrained
by the uniqueness statement.

## Main definitions

* `labels` assigns bits to ports. `edgeBits` reads the two matched edges for each consumer.
  `labels_input_unused`, `labels_gate_unused`, `labels_output_copy` and `labels_output_unused`
  give the labels of the ports that no pair reaches.

## Main results

* `labels_check` gives a checked assignment for each input.
* `existsUnique_edgeBits`: the assignment to the actual matched bits is unique.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open Circuits Circuits.Boolean Jobs.CheckerPins

variable {n o : ℕ} (c : Circuit signature n o)

private def consumerWire : CircuitConsumer c → Wire n c.size
  | .inl ⟨g, a⟩ => (c.program.lines g).wires a
  | .inr j => c.outputs j

private theorem consumerWire_num (a : CircuitConsumer c) :
    (consumerWire c a).toNat = circuitWire c a := by
  rcases a with ⟨g, j⟩ | i <;> rfl

private def usageValue {L : Layout} (order : Fin L.count ≃ CircuitConsumer c)
    (x : BitString n) (i : Fin L.count) : Bool :=
  c.program.trace interpretation x (consumerWire c (order i))

private def operandValue (x : BitString n) (g : Fin c.size) (p : ℕ) : Bool :=
  if ha : p < signature.Arity (c.program.lines g).op then
    c.program.trace interpretation x ((c.program.lines g).wires ⟨p, ha⟩)
  else false

private def portValue {L : Layout} (order : Fin L.count ≃ CircuitConsumer c)
    (x : BitString n) (v p : ℕ) : Bool :=
  if h : v < n then if p = 1 then false else x ⟨v, h⟩
  else if hg : v < n + c.size then
    let g : Fin c.size := ⟨v - n, by omega⟩
    if p = 2 then c.program.trace interpretation x (.gate g)
    else operandValue c x g p
  else if ho : v < n + c.size + o then
    if p = 2 then false else c.eval interpretation x ⟨v - (n + c.size), by omega⟩
  else if hj : v < n + c.size + o + L.count then
    usageValue c order x ⟨v - (n + c.size + o), by omega⟩
  else false

/-- The actual Boolean evaluation gives a label for every raw port in the emitted graph. -/
def labels {L : Layout} (order : Fin L.count ≃ CircuitConsumer c) (x : BitString n)
    (p : ℕ) : Bool :=
  portValue c order x (p / 3) (p % 3)

/-- A raw address beyond the allocated vertices has the default label `false`. -/
theorem labels_outside {L : Layout} (order : Fin L.count ≃ CircuitConsumer c)
    (x : BitString n) (p : ℕ) (hp : n + c.size + o + L.count ≤ p / 3) :
    labels c order x p = false := by
  unfold labels portValue
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega)]

private theorem labels_port {L : Layout} (order : Fin L.count ≃ CircuitConsumer c)
    (x : BitString n) (v j : ℕ) (hj : j < 3) :
    labels c order x (3 * v + j) = portValue c order x v j := by
  have hd : (3 * v + j) / 3 = v := by omega
  have hm : (3 * v + j) % 3 = j := by omega
  rw [labels, hd, hm]

private theorem labels_input {L : Layout} (order : Fin L.count ≃ CircuitConsumer c)
    (x : BitString n) (i : Fin n) (j : Fin 3) (hj : j.val ≠ 1) :
    labels c order x (3 * i.val + j.val) = x i := by
  rw [labels_port c order x _ _ j.isLt, portValue, dite_eq_left i.isLt, ite_eq_right hj]

private theorem labels_gate {L : Layout} (order : Fin L.count ≃ CircuitConsumer c)
    (x : BitString n) (g : Fin c.size) :
    labels c order x (3 * (n + g.val) + 2) = c.program.trace interpretation x (.gate g) := by
  rw [labels_port c order x _ _ (by decide), portValue, dite_eq_right (by omega),
    dite_eq_left (by omega)]
  simp only [Nat.add_sub_cancel_left, ite_true]

private theorem labels_wire {L : Layout} (order : Fin L.count ≃ CircuitConsumer c)
    (x : BitString n) (w : Wire n c.size) :
    labels c order x (3 * w.toNat + 2) = c.program.trace interpretation x w := by
  cases w with
  | input i => exact labels_input c order x i 2 (by decide)
  | gate g => exact labels_gate c order x g

private theorem labels_operand {L : Layout} (order : Fin L.count ≃ CircuitConsumer c)
    (x : BitString n) (g : Fin c.size) (a : Fin (signature.Arity (c.program.lines g).op)) :
    labels c order x (circuitOwner c (.inl ⟨g, a⟩)) =
      c.program.trace interpretation x ((c.program.lines g).wires a) := by
  have ha := a.isLt.trans_le (arity_le_two (c.program.lines g).op)
  rw [circuitOwner_inl, labels_port c order x _ _ (by omega), portValue, dite_eq_right (by omega),
    dite_eq_left (by omega), ite_eq_right (by omega)]
  have he (h : n + g.val - n < c.size) : (⟨n + g.val - n, h⟩ : Fin c.size) = g :=
    Fin.ext (Nat.add_sub_cancel_left ..)
  simp only [he]
  rw [operandValue, dite_eq_left a.isLt]

private theorem labels_output_port {L : Layout} (order : Fin L.count ≃ CircuitConsumer c)
    (x : BitString n) (j : Fin o) (p : Fin 3) :
    labels c order x (3 * (n + c.size + j.val) + p.val) =
      if p.val = 2 then false else c.eval interpretation x j := by
  rw [labels_port c order x _ _ p.isLt, portValue, dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_left (by omega)]
  simp only [Nat.add_sub_cancel_left]

private theorem labels_output {L : Layout} (order : Fin L.count ≃ CircuitConsumer c)
    (x : BitString n) (j : Fin o) :
    labels c order x (circuitOwner c (.inr j)) = c.eval interpretation x j :=
  labels_output_port c order x j 0

/-- The middle port of an input vertex is labelled false. -/
theorem labels_input_unused {L : Layout} (order : Fin L.count ≃ CircuitConsumer c)
    (x : BitString n) (i : Fin n) : labels c order x (3 * i.val + 1) = false := by
  rw [labels_port c order x _ _ (by decide), portValue, dite_eq_left i.isLt]
  rfl

/-- An operand port beyond the arity of its gate is labelled false. -/
theorem labels_gate_unused {L : Layout} (order : Fin L.count ≃ CircuitConsumer c)
    (x : BitString n) (g : Fin c.size) (j : Fin 2)
    (hj : signature.Arity (c.program.lines g).op ≤ j.val) :
    labels c order x (3 * (n + g.val) + j.val) = false := by
  rw [labels_port c order x _ _ (by omega), portValue, dite_eq_right (by omega),
    dite_eq_left (by omega), ite_eq_right (by omega)]
  simp only [Nat.add_sub_cancel_left, operandValue, dite_eq_right (Nat.not_lt_of_ge hj)]

/-- The exterior copy port of an output vertex carries the evaluated output. -/
theorem labels_output_copy {L : Layout} (order : Fin L.count ≃ CircuitConsumer c)
    (x : BitString n) (j : Fin o) :
    labels c order x (3 * (n + c.size + j.val) + 1) = c.eval interpretation x j :=
  labels_output_port c order x j 1

/-- The last port of an output vertex is labelled false. -/
theorem labels_output_unused {L : Layout} (order : Fin L.count ≃ CircuitConsumer c)
    (x : BitString n) (j : Fin o) :
    labels c order x (3 * (n + c.size + j.val) + 2) = false :=
  labels_output_port c order x j 2

private theorem labels_receiver {L : Layout} (order : Fin L.count ≃ CircuitConsumer c)
    (x : BitString n) (a : CircuitConsumer c) :
    labels c order x (circuitOwner c a) = c.program.trace interpretation x (consumerWire c a) := by
  rcases a with ⟨g, s⟩ | j
  · exact labels_operand c order x g s
  · exact labels_output c order x j

private theorem labels_junction {L : Layout} (order : Fin L.count ≃ CircuitConsumer c)
    (x : BitString n) (hW : L.wireCount = n + c.size + o) (i : Fin L.count) (j : Fin 3) :
    labels c order x (3 * (L.wireCount + i.val) + j.val) = usageValue c order x i := by
  rw [labels_port c order x _ _ j.isLt, portValue, hW, dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
  simp only [Nat.add_sub_cancel_left]

private theorem labels_upstream {L : Layout} (order : Fin L.count ≃ CircuitConsumer c)
    (rest : ℕ → ℕ) (x : BitString n) (hW : L.wireCount = n + c.size + o)
    (k : ℕ) (hk : k ≤ L.count)
    (w : Wire n c.size) :
    labels c order x (upstream L (circuitConsumerMemory c L order rest) w.toNat k) =
      c.program.trace interpretation x w := by
  induction k with
  | zero => exact labels_wire c order x w
  | succ k ih =>
    by_cases h : circuitConsumerMemory c L order rest (L.useBase + 2 * k) = w.toNat
    · let i : Fin L.count := ⟨k, by omega⟩
      have hi' : consumerWire c (order i) = w := Wire.toNat_injective (by
        rw [consumerWire_num, ← circuitConsumerMemory_wire c L order rest i]
        exact h)
      simpa only [upstream_succ, h, ite_true, usageValue, hi', Fin.val_two] using
        labels_junction c order x hW i 2
    · simp only [upstream_succ, h, ite_false]
      exact ih (by omega)

/-- For every assignment to the original inputs, the actual circuit trace gives labels
satisfying the emitted pair equalities and all literal truth-table checks. -/
theorem labels_check {L : Layout} (order : Fin L.count ≃ CircuitConsumer c)
    (rest : ℕ → ℕ) (x : BitString n) (hW : L.wireCount = n + c.size + o) :
    CircuitChecks c L order rest x (labels c order x) := by
  refine ⟨fun i => ⟨?_, ?_⟩, fun i => ?_, fun i => labels_input c order x i 0 (by decide),
    fun i => ?_, fun g => ?_⟩
  · have hup := labels_upstream c order rest x hW i.val i.isLt.le (consumerWire c (order i))
    have hnum := consumerWire_num c (order i)
    have hj : labels c order x (3 * (L.wireCount + i.val)) = usageValue c order x i :=
      labels_junction c order x hW i 0
    grind [usageValue]
  · have hrec := labels_receiver c order x (order i)
    have hj : labels c order x (3 * (L.wireCount + i.val) + 1) = usageValue c order x i :=
      labels_junction c order x hW i 1
    grind [usageValue]
  · have h0 : labels c order x (3 * (L.wireCount + i.val)) = usageValue c order x i :=
      labels_junction c order x hW i 0
    have h1 : labels c order x (3 * (L.wireCount + i.val) + 1) = usageValue c order x i :=
      labels_junction c order x hW i 1
    have h2 : labels c order x (3 * (L.wireCount + i.val) + 2) = usageValue c order x i :=
      labels_junction c order x hW i 2
    grind
  · have h0 : labels c order x (3 * i.val) = x i := labels_input c order x i 0 (by decide)
    have h2 : labels c order x (3 * i.val + 2) = x i := labels_input c order x i 2 (by decide)
    simp [h0, h2]
  · simp only [test_gate, Fin.val_two, beq_iff_eq, labels_gate, c.program.trace_gate]
    congr 1
    funext a
    exact labels_operand c order x g a

private theorem pair_bit_eq_trace {L : Layout} (order : Fin L.count ≃ CircuitConsumer c)
    (rest : ℕ → ℕ) (x : BitString n) (bits : ℕ → Bool)
    (h : CircuitChecks c L order rest x bits) (i : Fin L.count) (j : Fin 4) :
    bits (pairWords L (circuitConsumerMemory c L order rest) i.val j) =
      usageValue c order x i := by
  have hr := receiving_value L _ bits h.pairs h.junctions i
  have hw := h.wire_eq (consumerWire c (order i))
  have hnum := consumerWire_num c (order i)
  have hp := h.pairs i
  have hj := h.junctions i
  fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    grind [usageValue]

/-- All accepted labellings agree with the canonical evaluation on every emitted pair endpoint.
In particular, each fixed input admits exactly one assignment to the physical matched bits. -/
theorem pair_labels_unique {L : Layout} (order : Fin L.count ≃ CircuitConsumer c)
    (rest : ℕ → ℕ) (x : BitString n) (hW : L.wireCount = n + c.size + o)
    (bits : ℕ → Bool) (h : CircuitChecks c L order rest x bits) (i : Fin L.count) (j : Fin 4) :
    bits (pairWords L (circuitConsumerMemory c L order rest) i.val j) =
      labels c order x (pairWords L (circuitConsumerMemory c L order rest) i.val j) :=
  (pair_bit_eq_trace c order rest x bits h i j).trans
    (pair_bit_eq_trace c order rest x _ (labels_check c order rest x hW) i j).symm

/-- Label each physical feed or delivery pair by its first endpoint. -/
def edgeBits (L : Layout) (m : ℕ → ℕ) (bits : ℕ → Bool) : Fin L.count × Fin 2 → Bool :=
  fun e => bits (pairWords L m e.1.val ⟨2 * e.2.val, by
    have := e.2.isLt
    omega⟩)

/-- Each fixed assignment of the circuit inputs has exactly one extension to the physical
matched bits of the generated graph. -/
theorem existsUnique_edgeBits {L : Layout} (order : Fin L.count ≃ CircuitConsumer c)
    (rest : ℕ → ℕ) (x : BitString n) (hW : L.wireCount = n + c.size + o) :
    let m := circuitConsumerMemory c L order rest
    ∃! a : Fin L.count × Fin 2 → Bool, ∃ bits,
      CircuitChecks c L order rest x bits ∧ a = edgeBits L m bits := by
  let m := circuitConsumerMemory c L order rest
  refine ⟨edgeBits L m (labels c order x), ⟨_, labels_check c order rest x hW, rfl⟩, ?_⟩
  rintro a ⟨bits, hc, rfl⟩
  funext e
  exact pair_labels_unique c order rest x hW bits hc e.1 _

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
