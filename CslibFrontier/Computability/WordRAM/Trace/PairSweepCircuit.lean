/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PairSweepMatching
public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Computability.Circuit.WireNumber
import CslibFrontier.Computability.Circuit.Boolean.Formula

/-!
# Actual circuit arguments and output wires supply the native pair sweep

Each gate argument or designated output gives one ordered consumer row, with its
actual wire number and its distinct receiving port. The native sweep over these
literal rows is linear in the size of the circuit and its input and output widths.

## Main definitions

* `CircuitConsumer` distinguishes input positions even when two of them read the same wire.
* `circuitConsumerMemory` writes each wire number beside its receiving port.

## Main results

* `circuitConsumerMemory_valid`: the actual argument and output rows satisfy the matching
  hypotheses.
* `initializedCode_circuit_terminal` bounds the sweep time and identifies the endpoints
  of the distinct packed locations.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open Circuits Circuits.Boolean Jobs PackedAddress Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-- All actual Boolean gate arguments and the designated circuit outputs. -/
abbrev CircuitConsumer {n m : ℕ} (c : Circuit signature n m) :=
  (Σ g : Fin c.size, Fin (signature.Arity (c.program.lines g).op)) ⊕ Fin m

variable {n m : ℕ} (c : Circuit signature n m)

/-- The circuit wire referenced by a gate argument or a designated output. -/
@[expose] def circuitWire : CircuitConsumer c → ℕ
  | .inl ⟨g, a⟩ => ((c.program.lines g).wires a).toNat
  | .inr o => (c.outputs o).toNat

/-- Wire index of a gate-argument consumer. -/
@[simp, scoped grind =]
theorem circuitWire_inl (g : Fin c.size) (a : Fin (signature.Arity (c.program.lines g).op)) :
    circuitWire c (.inl ⟨g, a⟩) = ((c.program.lines g).wires a).toNat := rfl

/-- The raw receiving port of a gate argument or a designated output vertex. -/
@[expose] def circuitOwner : CircuitConsumer c → ℕ
  | .inl ⟨g, a⟩ => 3 * (n + g.val) + a.val
  | .inr o => 3 * (n + c.size + o.val)

/-- Receiving port of a gate-argument consumer. -/
@[simp, scoped grind =]
theorem circuitOwner_inl (g : Fin c.size) (a : Fin (signature.Arity (c.program.lines g).op)) :
    circuitOwner c (.inl ⟨g, a⟩) = 3 * (n + g.val) + a.val := rfl

/-- Receiving port of a designated-output consumer. -/
@[simp, scoped grind =]
theorem circuitOwner_inr (o : Fin m) :
    circuitOwner c (.inr o) = 3 * (n + c.size + o.val) := rfl

private theorem circuitWire_lt (a : CircuitConsumer c) :
    circuitWire c a < n + c.size + m := by
  cases a with
  | inl ga => exact ((c.program.lines ga.1).wires ga.2).toNat_lt.trans_le (Nat.le_add_right ..)
  | inr o => exact (c.outputs o).toNat_lt.trans_le (Nat.le_add_right ..)

private theorem circuitOwner_lt (a : CircuitConsumer c) :
    circuitOwner c a < 3 * (n + c.size + m) := by
  rcases a with ⟨g, a⟩ | o
  · have := arity_le_two (c.program.lines g).op
    grind
  · grind

private theorem circuitOwner_port (a : CircuitConsumer c) : circuitOwner c a % 3 < 2 := by
  rcases a with ⟨g, a⟩ | o
  · have := arity_le_two (c.program.lines g).op
    grind
  · grind

private theorem circuitOwner_injective : Function.Injective (circuitOwner c) := by
  rintro (⟨g, a⟩ | o) (⟨g', a'⟩ | o') he
  · have := arity_le_two (c.program.lines g).op
    have := arity_le_two (c.program.lines g').op
    have hg : g = g' := Fin.ext (by grind)
    subst g'
    exact congrArg (Sum.inl ∘ Sigma.mk g) (Fin.ext (by grind))
  · have := arity_le_two (c.program.lines g).op
    grind
  · have := arity_le_two (c.program.lines g').op
    grind
  · exact congrArg Sum.inr (Fin.ext (by grind))

/-- The consumer matrix is linear in the checked circuit's number of gates and outputs. -/
theorem card_circuitConsumer_le : Fintype.card (CircuitConsumer c) ≤ 2 * c.size + m := by
  simp only [CircuitConsumer, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  suffices h : ∑ g : Fin c.size, signature.Arity (c.program.lines g).op ≤
      ∑ _ : Fin c.size, 2 by simpa [Nat.mul_comm] using Nat.add_le_add_right h m
  exact Finset.sum_le_sum (fun g _ => arity_le_two (c.program.lines g).op)

/-- The literal ordered two-word rows of the circuit, placed into one reserved input region. -/
@[expose] def circuitConsumerMemory (L : Layout) (order : Fin L.count ≃ CircuitConsumer c)
    (rest : ℕ → ℕ) (a : ℕ) : ℕ :=
  if h : L.useBase ≤ a ∧ a < L.useBase + 2 * L.count then
    let u := (a - L.useBase) / 2
    let i : Fin L.count := ⟨u, by
      dsimp [u]
      omega⟩
    let x := order i
    if (a - L.useBase) % 2 = 0 then circuitWire c x else circuitOwner c x
  else rest a

/-- The first word of ordered row `i` holds the consumer's source wire. -/
@[simp, scoped grind =]
theorem circuitConsumerMemory_wire (L : Layout) (order : Fin L.count ≃ CircuitConsumer c)
    (rest : ℕ → ℕ) (i : Fin L.count) :
    circuitConsumerMemory c L order rest (L.useBase + 2 * i.val) = circuitWire c (order i) := by
  unfold circuitConsumerMemory
  rw [dite_eq_left (by omega)]
  have hi : (⟨(L.useBase + 2 * i.val - L.useBase) / 2, by omega⟩ : Fin L.count) = i :=
    Fin.ext (by grind)
  simp only [hi, ite_eq_left (by omega : (L.useBase + 2 * i.val - L.useBase) % 2 = 0)]

/-- The second word of ordered row `i` holds the consumer's receiving port. -/
@[simp, scoped grind =]
theorem circuitConsumerMemory_owner (L : Layout) (order : Fin L.count ≃ CircuitConsumer c)
    (rest : ℕ → ℕ) (i : Fin L.count) :
    circuitConsumerMemory c L order rest (L.useBase + 2 * i.val + 1) =
      circuitOwner c (order i) := by
  unfold circuitConsumerMemory
  rw [dite_eq_left (by omega)]
  have hi : (⟨(L.useBase + 2 * i.val + 1 - L.useBase) / 2, by omega⟩ : Fin L.count) = i :=
    Fin.ext (by grind)
  simp only [hi, ite_eq_right (by omega : ¬(L.useBase + 2 * i.val + 1 - L.useBase) % 2 = 0)]

/-- Each ordered row points to its actual argument or designated output and its receiving port. -/
theorem circuitConsumerMemory_pair (L : Layout) (order : Fin L.count ≃ CircuitConsumer c)
    (rest : ℕ → ℕ) (i : Fin L.count) :
    circuitConsumerMemory c L order rest (L.useBase + 2 * i.val) = circuitWire c (order i) ∧
      circuitConsumerMemory c L order rest (L.useBase + 2 * i.val + 1) =
        circuitOwner c (order i) :=
  ⟨circuitConsumerMemory_wire c L order rest i, circuitConsumerMemory_owner c L order rest i⟩

/-- A circuit's ordered argument and output records meet the bounded matching contract. -/
theorem circuitConsumerMemory_valid (L : Layout) (order : Fin L.count ≃ CircuitConsumer c)
    (rest : ℕ → ℕ) (hW : n + c.size + m ≤ L.wireCount) :
    ConsumerTable L (circuitConsumerMemory c L order rest) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i j h => ?_⟩
  · simpa only [circuitConsumerMemory_wire c L order rest ⟨i, hi⟩] using
      (circuitWire_lt c _).trans_le hW
  · simpa only [circuitConsumerMemory_owner c L order rest ⟨i, hi⟩] using
      (circuitOwner_lt c _).trans_le (Nat.mul_le_mul_left 3 hW)
  · simpa only [circuitConsumerMemory_owner c L order rest ⟨i, hi⟩] using circuitOwner_port c _
  · simp only [circuitConsumerMemory_owner] at h
    exact order.injective (circuitOwner_injective c h)

/-- Native pair generation from the circuit's literal ordered argument and output records,
with an instruction bound linear in the original circuit dimensions. -/
theorem initializedCode_circuit_terminal (w : ℕ) (L : Layout)
    (order : Fin L.count ≃ CircuitConsumer c)
    (rest : ℕ → ℕ) (hW : L.wireCount = n + c.size + m) (hs : L.Separated)
    (hw : Fits w (L.endBound + 2)) (program : Desc) (width : ℕ) (hn : 24 ≤ width)
    (hhead : 2 * ((delimit (eDesc program)).length + 1) ≤ width) :
    let words := circuitConsumerMemory c L order rest
    let tab := circuitConsumerMemory_valid c L order rest hW.ge
    ∃ result : Data 16, ExecWithin w initializedCode (initializedData L words) result
      (6 * (n + c.size + m) + 21 * (2 * c.size + m) + 4) ∧
      (∀ a < L.tableBase, result.mem a = words a) ∧
      TerminalTable L words result.mem ∧
      ∀ (i : Fin L.count) (j : Fin 4),
        let a := result.mem (L.pairBase + 4 * i.val + j.val)
        let p := matchedPackedPorts L words tab program width hn hhead (i, j)
        Fits w a ∧ endpoint width (delimit (eDesc program)).length a = (p.1.val, p.2.val) := by
  let words := circuitConsumerMemory c L order rest
  let tab := circuitConsumerMemory_valid c L order rest hW.ge
  obtain ⟨result, hr, hframe, ht, hmatching⟩ :=
    initializedCode_matching_terminal w L words hs hw tab program width hn hhead
  have hcard : L.count = Fintype.card (CircuitConsumer c) := by
    simpa only [Fintype.card_fin] using Fintype.card_congr order
  have hbound := card_circuitConsumer_le c
  exact ⟨result, hr.within.mono (by omega), hframe, ht, hmatching⟩

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
