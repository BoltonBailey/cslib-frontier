/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PairSweepCircuit
public import CslibFrontier.Computability.WordRAM.Trace.CheckerPins

/-!
# A canonical order and layout of circuit consumers

The argument slots of a Boolean circuit are enumerated gate by gate, each gate's operands in
order, followed by the designated outputs. The consumer source, per-wire table and raw pair
regions of the native pair sweep then use consecutive addresses from a base address, and the
packed pair output follows them. Neither the order nor the layout depends on circuit
evaluations or witnesses.

We also give each vertex of the circuit's checker graph a local check. The vertices are numbered
as `circuitOwner` and `consumerLayout` number them: the `n` inputs, the `c.size` gates and the `o`
designated outputs, then one fan-out junction per consumer in `orderedConsumers`. Each vertex has
three ports, and `circuitKind` chooses its truth-table check from `Kind`: an input copies its
first port to its third, a gate tests its De Morgan operation with operands on the first two
ports and the result on the third, a designated output equates its first two ports, and a
junction equates all three.

## Main definitions

* `gateConsumers`: the argument slots of one gate, in operand order.
* `orderedConsumers`: all argument slots gate by gate, followed by the designated outputs.
* `consumerOrder`: the position of each consumer in `orderedConsumers`.
* `consumerLayout`: consecutive source, table and raw pair regions from a base address.
* `nativeLayout` (definitions only): the source, consumer and checker pin bases.
* `packedPairBase`: the packed pair output immediately after the raw pair region.
* `circuitKind`: the local check at each vertex of the circuit's checker graph.

## Main results

* `nodup_orderedConsumers`, `mem_orderedConsumers`: every consumer occurs exactly once.
* `length_orderedConsumers_le`: there are at most `2 * c.size + o` consumers.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open Circuits Circuits.Boolean

variable {n o : ℕ} (c : Circuit signature n o)

/-- The argument slots of gate `g`, in operand order. -/
@[expose] def gateConsumers (g : Fin c.size) : List (CircuitConsumer c) :=
  List.ofFn (fun a : Fin (signature.Arity (c.program.lines g).op) => .inl ⟨g, a⟩)

/-- All argument slots of `c`, gate by gate in operand order, followed by the designated
outputs. -/
@[expose] def orderedConsumers : List (CircuitConsumer c) :=
  (List.finRange c.size).flatMap (gateConsumers c) ++ List.ofFn Sum.inr

private theorem gateConsumers_gate {g j : Fin c.size}
    {a : Fin (signature.Arity (c.program.lines g).op)}
    (h : (Sum.inl ⟨g, a⟩ : CircuitConsumer c) ∈ gateConsumers c j) : g = j := by
  rcases List.mem_ofFn.mp h with ⟨k, hk⟩
  exact (congrArg Sigma.fst (Sum.inl.inj hk)).symm

/-- No consumer occurs twice in the canonical order. -/
theorem nodup_orderedConsumers : (orderedConsumers c).Nodup := by
  refine List.nodup_append'.mpr ⟨List.nodup_flatMap.mpr ⟨fun g _ =>
    List.nodup_ofFn_ofInjective (fun _ _ h => eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2),
    (List.nodup_finRange _).imp fun {a b} hab => List.disjoint_left.mpr fun p ha hb => by
      obtain ⟨_, rfl⟩ := List.mem_ofFn.mp ha
      exact hab (gateConsumers_gate c hb)⟩,
    List.nodup_ofFn_ofInjective Sum.inr_injective, List.disjoint_left.mpr fun p ha hb => by
      obtain ⟨_, _, hg⟩ := List.mem_flatMap.mp ha
      obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hg
      obtain ⟨_, hj⟩ := List.mem_ofFn.mp hb
      cases hj⟩

/-- Every consumer occurs in the canonical order. -/
theorem mem_orderedConsumers (e : CircuitConsumer c) : e ∈ orderedConsumers c := by
  rcases e with ⟨g, a⟩ | j
  · apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨g, List.mem_finRange g, List.mem_ofFn.mpr ⟨a, rfl⟩⟩
  · apply List.mem_append_right
    exact List.mem_ofFn.mpr ⟨j, rfl⟩

/-- Position `i` of `orderedConsumers c`, as an equivalence onto all consumers. -/
@[expose] def consumerOrder : Fin (orderedConsumers c).length ≃ CircuitConsumer c :=
  List.Nodup.getEquivOfForallMemList _ (nodup_orderedConsumers c) (mem_orderedConsumers c)

/-- A circuit has at most two argument slots per gate plus its designated outputs. -/
theorem length_orderedConsumers_le : (orderedConsumers c).length ≤ 2 * c.size + o := by
  have hc := Fintype.card_congr (consumerOrder c)
  rw [Fintype.card_fin] at hc
  exact hc ▸ card_circuitConsumer_le c

/-- The source, upstream table and raw pair tape occupy consecutive disjoint regions. -/
@[expose] def consumerLayout (base : ℕ) : Layout :=
  let count := (orderedConsumers c).length
  let vertices := n + c.size + o
  let table := base + 2 * count
  ⟨base, table, table + vertices, vertices, count⟩

/-- The wire count of `consumerLayout` is the total number of inputs, gates, and outputs. -/
@[simp]
theorem consumerLayout_wireCount (base : ℕ) :
    (consumerLayout c base).wireCount = n + c.size + o := rfl

/-- The packed pair output immediately follows the raw pair tape. -/
@[expose] def packedPairBase (base : ℕ) : ℕ :=
  let L := consumerLayout c base
  L.pairBase + 4 * L.count

/-- One check for each input, gate, output and ordered consumer junction. -/
abbrev checkerVertexCount : ℕ := n + c.size + o + (orderedConsumers c).length

/-- Addresses of the source tapes and native work regions, in their allocation order. -/
structure NativeLayout where
  /-- Padded source rows, starting at the address supplied by the caller. -/
  rows : ℕ
  /-- Ordered consumers and the intermediate matching work regions. -/
  consumers : ℕ
  /-- Packed checker words, immediately after the vertex opcodes. -/
  pins : ℕ

/-- The fixed address plan for the graph of a standard Boolean circuit. -/
@[expose] def nativeLayout (base : ℕ) : NativeLayout :=
  let opcodes := base + 3 * (c.size + o)
  let consumers := opcodes + c.size
  let pairs := packedPairBase c consumers
  let tags := pairs + 8 * (consumerLayout c consumers).count
  let pins := tags + checkerVertexCount c
  ⟨base, consumers, pins⟩

/-- The local check at each vertex of the circuit's checker graph. Vertices are numbered as in
`consumerLayout`: the inputs, gates and designated outputs, then one fan-out junction per
consumer in `orderedConsumers`. -/
@[expose] def circuitKind (i : Fin (checkerVertexCount c)) :
    Jobs.CheckerPins.Kind :=
  if hi : i.val < n then .copyOutput
  else if hg : i.val < n + c.size then
    .gate (c.program.lines ⟨i.val - n, by omega⟩).op
  else if i.val < n + c.size + o then .copyBoundary else .junction

open scoped Nat

/-- Words needed for the checker vertices at capacity `width / 24`. Below width 24
the capacity is zero, so the formal quotient is zero and does not describe a packing. -/
@[expose] def checkerWordCount (width : ℕ) : ℕ :=
  checkerVertexCount c ⌈/⌉ (width / 24)

/-- The packed checker region has linear bit volume, including the final partial word. -/
theorem checkerWordCount_volume (width : ℕ) (h : 24 ≤ width) :
    checkerWordCount c width * width ≤ 47 * (n + 3 * c.size + 2 * o + width) := by
  have := length_orderedConsumers_le c
  exact (Jobs.packed_allocation_le (checkerVertexCount c) width h).trans (by
    unfold checkerVertexCount
    omega)

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
