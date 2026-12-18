/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CanonicalConsumer
public import CslibFrontier.Computability.WordRAM.Trace.CompleteGraphLabels

/-!
# Canonical circuit graph checks in vertex order

Each input, gate, output and fan-out junction contributes one record with three numbered pins.
The exterior pins fix input values and unused fields. Together with the emitted pairs, the
record tests are equivalent to the complete graph labelling conditions.

## Main definitions

* `checkerRecords` lists the local tests and their port addresses in vertex order.
* `ExteriorPins` specifies the required input values and unused fields.

## Main results

* `checkerRecords_length` counts the records.

* `checkerRecords_iff` relates the local labels to all three graph conditions.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open Circuits Circuits.Boolean Jobs.CheckerPins

variable {n o : ℕ} (c : Circuit signature n o)

/-- The native canonical order has one input, gate and output vertex each, followed by
one junction per consumer. Each record refers to its three raw ports. -/
@[expose] def checkerRecords : List (Kind × (Fin 3 → ℕ)) :=
  List.ofFn fun v : Fin (n + c.size + o + (orderedConsumers c).length) =>
    (circuitKind c v, fun j => 3 * v.val + j.val)

/-- The checker records have exactly the number of vertices in the emitted graph. -/
@[simp] theorem checkerRecords_length :
    (checkerRecords c).length = n + c.size + o + (orderedConsumers c).length :=
  List.length_ofFn

/-- Input pins and ignored fields of the canonical graph. Other exterior fields are
determined by their local checker and remain available as output wires. -/
structure ExteriorPins (x : BitString n) (bits : ℕ → Bool) : Prop where
  /-- The first field of every input vertex carries its exterior bit. -/
  pinned : ∀ i : Fin n, bits (3 * i.val) = x i
  /-- The middle input field is ignored and pinned false. -/
  inputUnused : ∀ i : Fin n, bits (3 * i.val + 1) = false
  /-- An operand field beyond the actual gate arity is pinned false. -/
  gateUnused : ∀ (g : Fin c.size) (j : Fin 2),
    signature.Arity (c.program.lines g).op ≤ j.val → bits (3 * (n + g.val) + j.val) = false
  /-- The third field of an output vertex is ignored and pinned false. -/
  outputUnused : ∀ j : Fin o, bits (3 * (n + c.size + j.val) + 2) = false

/-- Checking the literal packed records and imposing the exact pair equalities and exterior
pins is equivalent to a complete accepting graph labelling. -/
theorem checkerRecords_iff (base : ℕ) (rest : ℕ → ℕ)
    (x : BitString n) (bits : ℕ → Bool) :
    let L := consumerLayout c base
    let order := consumerOrder c
    CompleteChecks (L := L) c order rest x bits ↔
      PairRelations L (circuitConsumerMemory c L order rest) bits ∧ ExteriorPins c x bits ∧
        (checkerRecords c).all (fun r => r.1.test (bits ∘ r.2)) = true := by
  let L := consumerLayout c base
  let order := consumerOrder c
  have hall : (checkerRecords c).all (fun r => r.1.test (bits ∘ r.2)) = true ↔
      ∀ v : Fin (n + c.size + o + (orderedConsumers c).length),
        (circuitKind c v).test (fun j => bits (3 * v.val + j.val)) = true := by
    simp only [checkerRecords, List.all_eq_true, List.mem_ofFn, forall_exists_index,
      forall_apply_eq_imp_iff, Function.comp_def]
  change CompleteChecks (L := L) c order rest x bits ↔
    PairRelations L (circuitConsumerMemory c L order rest) bits ∧ ExteriorPins c x bits ∧ _
  rw [hall, Fin.forall_fin_add, Fin.forall_fin_add, Fin.forall_fin_add]
  simp only [Fin.val_castAdd, Fin.val_natAdd, circuitKind]
  simp (disch := omega) only [
    dite_eq_left, dite_eq_right, ite_eq_left, ite_eq_right, Nat.add_sub_cancel_left, Fin.eta]
  constructor
  · intro h
    refine ⟨h.pairs, ⟨h.pinned, h.inputUnused, h.gateUnused, h.outputUnused⟩,
      ⟨⟨⟨h.inputs, h.gates⟩, h.outputCopy⟩, ?_⟩⟩
    intro i
    change ((bits (3 * (L.wireCount + i.val)) == bits (3 * (L.wireCount + i.val) + 1)) &&
      (bits (3 * (L.wireCount + i.val)) == bits (3 * (L.wireCount + i.val) + 2))) = true
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
    exact h.junctions i
  · rintro ⟨hp, hpin, ⟨⟨⟨hi, hg⟩, ho⟩, hj⟩⟩
    exact ⟨⟨hp, junctions_of_checker L bits hj, hpin.pinned, hi, hg⟩,
      hpin.inputUnused, hpin.gateUnused, ho, hpin.outputUnused⟩

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
