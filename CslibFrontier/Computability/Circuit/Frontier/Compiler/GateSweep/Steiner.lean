/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Formula
public import CslibFrontier.Computability.Circuit.Frontier.Compiler
public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Basic
import CslibFrontier.Computability.Circuit.CompositionLines
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort

/-!
# Junction-free signal frontiers and post-layout Steiner networks

`Cslib.Circuits.Frontier.Compiler.network` fixes a linear chain of degree-three fan-out junctions
for each signal before choosing a layout. Along a layout that visits consumers in another order,
several edges of one signal may cross the same cut even though all of them carry the same wire
value.

This file compiles a circuit `c` directly on its computation nodes `Node c` — its reachable inner
gates and output vertices, without fan-out junctions — and routes each non-constant signal along
its *post-layout* Steiner path for a given layout `π : Layout (Node c)`:

* **Signal supports and frontiers.** Each active signal `w : ActiveSignal c` (a reachable input or
  reachable inner gate; constant gates are omitted because their trace value is independent of the
  input) has a nonempty support `support c w ⊆ Node c` consisting of its consumers and, for a gate,
  the gate itself (`support_nonempty`). The hyperedge cut of a node set `P` is `signalFrontier c P`:
  the active signals meeting both `P` and `Pᶜ`.
* **Incidence bounds.** For fan-in at most `r`, each inner-gate node belongs to at most `r + 1`
  supports and each output node to at most one (`ncard_activeSignal_mem_support_le`), so the
  support sizes sum to at most `(r + 1) s + m` (`sum_ncard_support_le`). Every reachable inner gate
  has support size at least two (`two_le_ncard_support_gate`), and forms a two-node directed edge to
  its unique consumer node when its fan-out is one (`exists_support_eq_pair_of_isUnitGateSignal`),
  leaving at most `s + 2 g_{≥2} + m` incidences on the remaining signals at fan-in two
  (`sum_ncard_support_nonUnit_le`).
* **Post-layout Steiner network** (`steinerNetwork c I Acc π`). Sorting each signal's support in
  `π`-order links consecutive nodes by `SteinerEdge c`. Exactly one edge of `w` crosses
  `π.initial t` when `w ∈ signalFrontier c (π.initial t)` and none otherwise, so every frontier of
  the network has size `(signalFrontier c (π.initial t)).ncard`
  (`ncard_frontier_steinerGraph_eq`). Exactness and uniqueness of satisfying assignments
  (`satisfies_steinerNetwork_iff`, `accepted_steinerNetwork`) make `Network.ncard_accepted_le`,
  `Network.abs_signedCount_accepted_le`, and `Network.hide` apply directly.

## Main definitions

* `Cslib.Circuits.Frontier.Compiler.Node`, `Cslib.Circuits.Frontier.Compiler.ActiveSignal`:
  computation nodes and non-constant reachable signals.
* `Cslib.Circuits.Frontier.Compiler.support`, `Cslib.Circuits.Frontier.Compiler.signalFrontier`,
  `Cslib.Circuits.Frontier.Compiler.signalWidth`: hyperedge supports, frontiers, and layout width.
* `Cslib.Circuits.Frontier.Compiler.multiFanoutGates`,
  `Cslib.Circuits.Frontier.Compiler.multiFanoutSize`: reachable inner gates of fan-out at least two.
* `Cslib.Circuits.Circuit.gateFanout`: syntactic consumer count of gate `g` across program lines
  and outputs.
* `Cslib.Circuits.Frontier.Compiler.SteinerEdge`, `Cslib.Circuits.Frontier.Compiler.steinerGraph`,
  `Cslib.Circuits.Frontier.Compiler.steinerNetwork`: the post-layout Steiner multigraph and
  constraint network.

## Main results

* `Cslib.Circuits.Frontier.Compiler.multiFanoutSize_le_innerSize`,
  `Cslib.Circuits.Frontier.Compiler.multiFanoutSize_le_card_gateFanout`,
  `Cslib.Circuits.Frontier.Compiler.multiFanoutSize_eq_zero_of_gateFanout_le_one`,
  `Cslib.Circuits.Frontier.Compiler.multiFanoutSize_toCircuit`: upper bounds and zero criteria for
  `multiFanoutSize`, including `multiFanoutSize F.toCircuit = 0` for every formula `F`.
* `Cslib.Circuits.Frontier.Compiler.eval_splice_signalFrontier`: splicing outputs across any node
  cut along `signalFrontier`.
* `Cslib.Circuits.Frontier.Compiler.ncard_frontier_steinerGraph_eq`,
  `Cslib.Circuits.Frontier.Compiler.width_steinerGraph_eq`: network frontiers equal signal
  frontiers.
* `Cslib.Circuits.Frontier.Compiler.satisfies_steinerNetwork_iff`,
  `Cslib.Circuits.Frontier.Compiler.accepted_steinerNetwork`,
  `Cslib.Circuits.Frontier.Compiler.accepted_steinerNetwork_single`: exactness and uniqueness.
-/

public section

namespace Cslib.Circuits.Frontier.Compiler

open Set

/-! ### Nodes, active signals, and hyperedge supports -/

section Supports

variable {σ : Signature} {n m : ℕ}

/-- A computation node of a circuit: a reachable inner gate or an output vertex. Constant gates
(arity zero) and fan-out junctions have no node. -/
inductive Node (c : Circuit σ n m) : Type
  /-- The node of a reachable inner gate. -/
  | gate (g : InnerGate c)
  /-- The node of an output. -/
  | output (o : Fin m)
  deriving DecidableEq

/-- Computation nodes are reachable inner gates and outputs. -/
@[expose] def Node.equiv (c : Circuit σ n m) : Node c ≃ InnerGate c ⊕ Fin m where
  toFun
    | .gate g => .inl g
    | .output o => .inr o
  invFun
    | .inl g => .gate g
    | .inr o => .output o
  left_inv u := by cases u <;> rfl
  right_inv s := by rcases s with g | o <;> rfl

instance (c : Circuit σ n m) : Finite (Node c) :=
  .of_equiv _ (Node.equiv c).symm

/-- Topological rank of a computation node: gate line index for inner gates, and `c.size + o` for
outputs. -/
@[expose] def Node.rank {c : Circuit σ n m} : Node c → ℕ
  | .gate g => g.val.val
  | .output o => c.size + o.val

/-- A circuit has at most `c.innerSize + m` computation nodes. -/
theorem card_node_le (c : Circuit σ n m) : Nat.card (Node c) ≤ c.innerSize + m := by
  rw [Nat.card_congr (Node.equiv c), Nat.card_sum, Nat.card_eq_fintype_card (α := Fin m),
    Fintype.card_fin]
  exact Nat.add_le_add_right (card_innerGate_le (c := c)) m

/-- A non-constant reachable signal of a circuit: a reachable input or a reachable inner gate. -/
inductive ActiveSignal (c : Circuit σ n m) : Type
  /-- A reachable input wire. -/
  | input (i : Fin n) (hi : Reach c (.input i))
  /-- A reachable inner gate. -/
  | gate (g : InnerGate c)
  deriving DecidableEq

variable {c : Circuit σ n m}

/-- The underlying wire of an active signal. -/
@[expose] def ActiveSignal.wire : ActiveSignal c → Wire n c.size
  | .input i _ => .input i
  | .gate ⟨g, _, _⟩ => .gate g

/-- Every active signal is reachable. -/
theorem ActiveSignal.reach : (w : ActiveSignal c) → Reach c w.wire
  | .input _ hi => hi
  | .gate ⟨_, hg, _⟩ => hg

/-- View an active signal as a `Signal`. -/
@[expose] def ActiveSignal.toSignal (w : ActiveSignal c) : Signal c :=
  ⟨w.wire, w.reach⟩

theorem ActiveSignal.toSignal_injective : Function.Injective (ActiveSignal.toSignal (c := c)) := by
  rintro (⟨_, _⟩ | ⟨⟨_, _, _⟩⟩) (⟨_, _⟩ | ⟨⟨_, _, _⟩⟩) h <;>
    simp only [toSignal, wire, Subtype.mk.injEq, Wire.input.injEq, Wire.gate.injEq,
      ActiveSignal.input.injEq, ActiveSignal.gate.injEq, reduceCtorEq] at h ⊢ <;>
    exact h

/-- Active signals correspond to reachable inputs and reachable inner gates. -/
@[expose] def ActiveSignal.equiv (c : Circuit σ n m) :
    ActiveSignal c ≃ {i : Fin n // Reach c (.input i)} ⊕ InnerGate c where
  toFun
    | .input i hi => .inl ⟨i, hi⟩
    | .gate g => .inr g
  invFun
    | .inl ⟨i, hi⟩ => .input i hi
    | .inr g => .gate g
  left_inv w := by cases w <;> rfl
  right_inv s := by rcases s with ⟨i, hi⟩ | g <;> rfl

instance (c : Circuit σ n m) : Finite (ActiveSignal c) :=
  .of_equiv _ (ActiveSignal.equiv c).symm

/-- Every argument slot belongs to a gate of positive arity, hence an `InnerGate`. -/
@[expose] def Slot.innerGate : Slot c → InnerGate c
  | ⟨⟨g, a⟩, hg⟩ => ⟨g, hg, (Fin.pos a).ne'⟩

/-- The computation node that owns a consumer: the gate of an argument slot, or the output node. -/
@[expose] def ownerNode : Consumer c → Node c
  | .inl a => .gate a.innerGate
  | .inr o => .output o

/-- The computation nodes that consume a signal. -/
@[expose] def consumerNodes (c : Circuit σ n m) (w : Signal c) : Set (Node c) :=
  ownerNode '' {t : Consumer c | consumed t = w}

variable (c) in
/-- **The hyperedge support** of an active signal on `Node c`: its consumer nodes, together with
its own gate node when it is an inner gate. -/
@[expose] def support : ActiveSignal c → Set (Node c)
  | .input i hi => consumerNodes c ⟨.input i, hi⟩
  | .gate g => insert (.gate g) (consumerNodes c (.gate g : ActiveSignal c).toSignal)

/-- Every signal has at least one consumer node. -/
theorem consumerNodes_nonempty (w : Signal c) : (consumerNodes c w).Nonempty := by
  have hpos := fanout_pos (c := c) w
  obtain ⟨⟨t, ht⟩⟩ := Nat.card_pos_iff.mp hpos
  exact ⟨ownerNode t, t, ht, rfl⟩

/-- Every reachable inner gate belongs to its own support. -/
theorem gate_mem_support (g : InnerGate c) : Node.gate g ∈ support c (.gate g) :=
  mem_insert _ _

/-- Every active signal has nonempty support. -/
theorem support_nonempty (w : ActiveSignal c) : (support c w).Nonempty := by
  cases w with
  | input i hi => exact consumerNodes_nonempty ⟨.input i, hi⟩
  | gate g => exact insert_nonempty _ _

/-- Every consumer of an inner gate has strictly larger `Node.rank` than that gate, by DAG
acyclicity. -/
private theorem rank_gate_lt_ownerNode {g : InnerGate c} {t : Consumer c}
    (ht : consumed t = (.gate g : ActiveSignal c).toSignal) :
    (Node.gate g).rank < (ownerNode t).rank := by
  rcases t with ⟨⟨h, a⟩, hh⟩ | o
  · have hw : (c.program.lines h).wires a = .gate g.val := congrArg Subtype.val ht
    exact Fin.lt_def.mp (c.program.lt_of_lines_wires_eq_gate h a g.val hw)
  · exact lt_of_lt_of_le g.val.isLt (Nat.le_add_right c.size o.val)

/-- Every reachable inner gate has at least two nodes in its support: itself and a consumer. -/
theorem two_le_ncard_support_gate (g : InnerGate c) :
    2 ≤ (support c (.gate g)).ncard := by
  obtain ⟨_, t, ht, rfl⟩ := consumerNodes_nonempty ((.gate g : ActiveSignal c).toSignal)
  have hne : (Node.gate g : Node c) ≠ ownerNode t :=
    fun h => (rank_gate_lt_ownerNode ht).ne (congrArg Node.rank h)
  exact (ncard_pair hne).symm.trans_le <|
    ncard_le_ncard (pair_subset_iff.mpr ⟨mem_insert _ _, mem_insert_of_mem _ ⟨t, ht, rfl⟩⟩)
      (toFinite _)

/-- A signal has at most `fanout c w` consumer nodes. -/
theorem ncard_consumerNodes_le (w : Signal c) : (consumerNodes c w).ncard ≤ fanout c w :=
  (ncard_image_le (toFinite _)).trans_eq (Nat.card_coe_set_eq _)

/-- If an inner gate has fan-out one, its support has size exactly two. -/
theorem ncard_support_gate_eq_two {g : InnerGate c}
    (h1 : fanout c ((.gate g : ActiveSignal c).toSignal) = 1) :
    (support c (.gate g)).ncard = 2 := by
  have := two_le_ncard_support_gate g
  have hhi : (support c (.gate g)).ncard ≤
      fanout c ((.gate g : ActiveSignal c).toSignal) + 1 :=
    (ncard_insert_le (Node.gate g) _).trans
      (Nat.add_le_add_right (ncard_consumerNodes_le ((.gate g : ActiveSignal c).toSignal)) 1)
  omega

private theorem mem_consumerNodes_of_mem_support {w : ActiveSignal c} {u : Node c}
    (hu : u ∈ support c w) (hne : ∀ g, w = .gate g → u ≠ .gate g) :
    u ∈ consumerNodes c w.toSignal := by
  cases w with
  | input _ _ => exact hu
  | gate g => exact (mem_insert_iff.mp hu).resolve_left (hne g rfl)

/-- Each output node belongs to the support of at most one active signal. -/
theorem ncard_activeSignal_mem_support_output_le (o : Fin m) :
    {w : ActiveSignal c | Node.output o ∈ support c w}.ncard ≤ 1 := by
  refine (ncard_le_one (toFinite _)).mpr fun w₁ hw₁ w₂ hw₂ => ?_
  have hmem {w : ActiveSignal c} (hw : Node.output o ∈ support c w) :
      w.toSignal = consumed (.inr o) := by
    obtain ⟨_ | o', ht, ho⟩ := mem_consumerNodes_of_mem_support hw (by simp)
    · cases ho
    · cases Node.output.inj ho
      exact ht.symm
  exact ActiveSignal.toSignal_injective ((hmem hw₁).trans (hmem hw₂).symm)

/-- When gates have fan-in at most `r`, each inner-gate node belongs to at most `r + 1` supports. -/
theorem ncard_activeSignal_mem_support_gate_le {r : ℕ} (hfan : c.FanInAtMost r)
    (g : InnerGate c) :
    {w : ActiveSignal c | Node.gate g ∈ support c w}.ncard ≤ r + 1 := by
  let slotSignal (a : Fin (σ.Arity (c.program.lines g.val).op)) : Signal c :=
    consumed (.inl ⟨⟨g.val, a⟩, g.property.1⟩)
  have hsub : ActiveSignal.toSignal '' {w : ActiveSignal c | Node.gate g ∈ support c w} ⊆
      insert ((.gate g : ActiveSignal c).toSignal) (range slotSignal) := by
    rintro _ ⟨w, hw, rfl⟩
    by_cases hwg : w = .gate g
    · exact Or.inl (congrArg ActiveSignal.toSignal hwg)
    · obtain ⟨⟨⟨h, a⟩, _⟩ | _, ht, ho⟩ := mem_consumerNodes_of_mem_support hw fun g' h' heq =>
          hwg (h'.trans (congrArg ActiveSignal.gate (Node.gate.inj heq).symm))
      · obtain rfl : h = g.val := congrArg Subtype.val (Node.gate.inj ho)
        exact Or.inr ⟨a, ht⟩
      · cases ho
  rw [← ncard_image_of_injective _ ActiveSignal.toSignal_injective]
  refine ((ncard_le_ncard hsub (toFinite _)).trans (ncard_insert_le _ _)).trans
    (Nat.add_le_add_right ?_ 1)
  rw [← image_univ]
  exact ((ncard_image_le (toFinite _)).trans_eq (by simp)).trans
    (Program.fanInAtMost_iff.mp hfan g.val)

/-- Every node belongs to the supports of at most `r + 1` active signals. -/
theorem ncard_activeSignal_mem_support_le {r : ℕ} (hfan : c.FanInAtMost r) (u : Node c) :
    {w : ActiveSignal c | u ∈ support c w}.ncard ≤ r + 1 := by
  cases u with
  | gate g => exact ncard_activeSignal_mem_support_gate_le hfan g
  | output o => exact (ncard_activeSignal_mem_support_output_le o).trans (Nat.le_add_left 1 r)

/-- At most `max r 1` *other* inner-gate nodes contain `u` in their support. -/
theorem ncard_gate_mem_support_ne_le {r : ℕ} (hfan : c.FanInAtMost r) (u : Node c) :
    {g : InnerGate c | u ∈ support c (.gate g) ∧ Node.gate g ≠ u}.ncard ≤ max r 1 := by
  rw [← ncard_image_of_injective _ fun _ _ h => ActiveSignal.gate.inj h]
  cases u with
  | output o =>
    refine (ncard_le_ncard ?_ (toFinite _)).trans
      ((ncard_activeSignal_mem_support_output_le o).trans (le_max_right r 1))
    rintro _ ⟨_, hg, rfl⟩
    exact hg.1
  | gate h =>
    have hmem : ActiveSignal.gate h ∈ {w : ActiveSignal c | Node.gate h ∈ support c w} :=
      mem_insert _ _
    have hdiff := ncard_sdiff_singleton_of_mem hmem
    have htot := ncard_activeSignal_mem_support_gate_le hfan h
    have hle : (ActiveSignal.gate '' {g : InnerGate c |
        Node.gate h ∈ support c (.gate g) ∧ Node.gate g ≠ .gate h}).ncard ≤
        ({w : ActiveSignal c | Node.gate h ∈ support c w} \ {.gate h}).ncard :=
      ncard_le_ncard (by
        rintro _ ⟨_, ⟨hg, hne⟩, rfl⟩
        exact ⟨hg, fun heq => hne (congrArg Node.gate (ActiveSignal.gate.inj heq))⟩) (toFinite _)
    omega

/-- **Total support incidences.** By double counting across `Node c`, the support sizes of all
active signals sum to at most `(r + 1) · |InnerGate c| + m`. -/
theorem sum_ncard_support_le_card_innerGate [Fintype (ActiveSignal c)] {r : ℕ}
    (hfan : c.FanInAtMost r) :
    ∑ w : ActiveSignal c, (support c w).ncard ≤
      (r + 1) * Nat.card (InnerGate c) + m := by
  classical
  have := Fintype.ofFinite (Node c)
  have := Fintype.ofFinite (InnerGate c)
  have hcard {α : Type} [Fintype α] (s : Set α) : s.ncard = ∑ x : α, if x ∈ s then 1 else 0 := by
    rw [Finset.sum_boole, ← ncard_coe_finset]
    exact congrArg Set.ncard (Set.ext fun _ => by simp)
  have hdouble : ∑ w : ActiveSignal c, (support c w).ncard =
      ∑ u : Node c, {w : ActiveSignal c | u ∈ support c w}.ncard := by
    simp_rw [hcard, mem_ofPred_eq]
    exact Finset.sum_comm
  rw [hdouble, ← (Node.equiv c).symm.sum_comp, Fintype.sum_sum_type]
  refine Nat.add_le_add ?_ ((Finset.sum_le_sum fun o _ =>
    ncard_activeSignal_mem_support_output_le o).trans_eq (by simp))
  exact (Finset.sum_le_sum fun g _ => ncard_activeSignal_mem_support_gate_le hfan g).trans_eq
    (by simp [Nat.card_eq_fintype_card, mul_comm])

/-- The support sizes of all active signals sum to at most `(r + 1) · c.innerSize + m`. -/
theorem sum_ncard_support_le [Fintype (ActiveSignal c)] {r : ℕ} (hfan : c.FanInAtMost r) :
    ∑ w : ActiveSignal c, (support c w).ncard ≤ (r + 1) * c.innerSize + m :=
  (sum_ncard_support_le_card_innerGate hfan).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left (r + 1) (card_innerGate_le (c := c))) m)

variable (c) in
/-- Reachable inner gates whose wire has fan-out at least two. -/
@[expose] def multiFanoutGates : Set (InnerGate c) :=
  {g : InnerGate c | 2 ≤ fanout c ((.gate g : ActiveSignal c).toSignal)}

variable (c) in
/-- The number of reachable inner gates of fan-out at least two (`g_{≥2}`). -/
@[expose] noncomputable def multiFanoutSize : ℕ :=
  (multiFanoutGates c).ncard

/-- At most `c.innerSize` reachable inner gates have fan-out at least two. -/
theorem multiFanoutSize_le_innerSize (c : Circuit σ n m) :
    multiFanoutSize c ≤ c.innerSize :=
  (ncard_le_card (multiFanoutGates c)).trans card_innerGate_le

/-- Syntactic consumer count of gate `g` in `c`: the number of argument slots across all program
lines reading `.gate g`, plus the number of circuit outputs equal to `.gate g`. -/
@[expose] def _root_.Cslib.Circuits.Circuit.gateFanout {σ : Signature} {n m : ℕ}
    (c : Circuit σ n m) (g : Fin c.size) : ℕ :=
  (∑ h : Fin c.size,
      (Finset.univ.filter fun a => (c.program.lines h).wires a = .gate g).card) +
    (Finset.univ.filter fun o : Fin m => c.outputs o = .gate g).card

private def consumerToSyntactic (g : InnerGate c) :
    {t : Consumer c // consumed t = (.gate g : ActiveSignal c).toSignal} →
      (Σ h : Fin c.size, {a : Fin (σ.Arity (c.program.lines h).op) //
        (c.program.lines h).wires a = .gate g.val}) ⊕
      {o : Fin m // c.outputs o = .gate g.val}
  | ⟨.inl ⟨⟨h, a⟩, _⟩, ht⟩ => .inl ⟨h, ⟨a, congrArg Subtype.val ht⟩⟩
  | ⟨.inr o, ht⟩ => .inr ⟨o, congrArg Subtype.val ht⟩

private theorem consumerToSyntactic_injective (g : InnerGate c) :
    Function.Injective (consumerToSyntactic (c := c) g) := by
  rintro ⟨⟨⟨_, _⟩, _⟩ | _, _⟩ ⟨⟨⟨_, _⟩, _⟩ | _, _⟩ h <;>
    simp only [consumerToSyntactic, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  · obtain ⟨rfl, ha⟩ := Sigma.mk.inj h
    obtain rfl := Subtype.mk.inj (eq_of_heq ha)
    rfl
  · obtain rfl := Subtype.mk.inj h
    rfl

/-- Semantic consumer fan-out of an inner gate is bounded by its syntactic `gateFanout`. -/
theorem fanout_gate_le_gateFanout (g : InnerGate c) :
    fanout c ((.gate g : ActiveSignal c).toSignal) ≤ c.gateFanout g.val := by
  calc fanout c ((.gate g : ActiveSignal c).toSignal)
      ≤ Nat.card ((Σ h : Fin c.size, {a : Fin (σ.Arity (c.program.lines h).op) //
          (c.program.lines h).wires a = .gate g.val}) ⊕
          {o : Fin m // c.outputs o = .gate g.val}) :=
        Nat.card_le_card_of_injective _ (consumerToSyntactic_injective g)
    _ = c.gateFanout g.val := by
        rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sigma]
        simp only [Fintype.card_subtype, Circuit.gateFanout]

/-- `multiFanoutSize c` is at most the number of gates with `2 ≤ c.gateFanout g`. -/
theorem multiFanoutSize_le_card_gateFanout (c : Circuit σ n m) :
    multiFanoutSize c ≤ (Finset.univ.filter fun g : Fin c.size => 2 ≤ c.gateFanout g).card := by
  rw [multiFanoutSize, ← Nat.card_coe_set_eq, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective
    (fun g => ⟨g.val.val, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, g.property.trans (fanout_gate_le_gateFanout g.val)⟩⟩)
    fun g₁ g₂ h => Subtype.ext (Subtype.ext (congrArg Subtype.val h :))

/-- If every gate of `c` has syntactic `gateFanout` at most one, `multiFanoutSize c = 0`. -/
theorem multiFanoutSize_eq_zero_of_gateFanout_le_one {c : Circuit σ n m}
    (h : ∀ g : Fin c.size, c.gateFanout g ≤ 1) : multiFanoutSize c = 0 := by
  refine Nat.eq_zero_of_le_zero ((multiFanoutSize_le_card_gateFanout c).trans ?_)
  rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun g _ => not_le_of_gt (lt_of_le_of_lt (h g) one_lt_two)

private theorem card_filter_wire_emb_eq {s' : ℕ} (c : Circuit σ n m)
    (f : Wire n c.size → Wire n s') {g' : Fin s'} (g : Fin c.size)
    (hf : ∀ w, f w = .gate g' ↔ w = .gate g) :
    (∑ h : Fin c.size,
        (Finset.univ.filter fun a => f ((c.program.lines h).wires a) = .gate g').card) +
      (Finset.univ.filter fun o : Fin m => f (c.outputs o) = .gate g').card =
    c.gateFanout g := by
  simp only [Circuit.gateFanout, hf]

private theorem card_filter_wire_emb_eq_zero {s' : ℕ} (c : Circuit σ n m)
    (f : Wire n c.size → Wire n s') {g' : Fin s'} (hf : ∀ w, f w ≠ .gate g') :
    (∑ h : Fin c.size,
        (Finset.univ.filter fun a => f ((c.program.lines h).wires a) = .gate g').card) +
      (Finset.univ.filter fun o : Fin m => f (c.outputs o) = .gate g').card = 0 := by
  simp [Finset.filter_eq_empty_iff.mpr fun _ _ => hf _]

private theorem gateFanout_append_split {m₁ m₂ : ℕ} (c₁ : Circuit σ n m₁)
    (c₂ : Circuit σ n m₂) (g' : Fin (c₁.size + c₂.size)) :
    (c₁.append c₂).gateFanout g' =
      ((∑ h : Fin c₁.size,
          (Finset.univ.filter fun a =>
            ((c₁.program.lines h).wires a).castAdd c₂.size = .gate g').card) +
        (Finset.univ.filter fun o : Fin m₁ =>
          (c₁.outputs o).castAdd c₂.size = .gate g').card) +
      ((∑ h : Fin c₂.size,
          (Finset.univ.filter fun a =>
            Program.appendedWire (Wire.input : Fin n → Wire n c₁.size)
              ((c₂.program.lines h).wires a) = .gate g').card) +
        (Finset.univ.filter fun o : Fin m₂ =>
          Program.appendedWire (Wire.input : Fin n → Wire n c₁.size)
            (c₂.outputs o) = .gate g').card) := by
  let d : Circuit σ n (m₁ + m₂) :=
    ⟨c₁.program.append Wire.input c₂.program,
      Fin.append (Wire.castAdd c₂.size ∘ c₁.outputs)
        (Program.appendedWire Wire.input ∘ c₂.outputs)⟩
  change d.gateFanout g' = _
  dsimp only [Circuit.gateFanout]
  rw [Fin.sum_univ_add]
  have h₁ (h : Fin c₁.size) :
      (Finset.univ.filter fun a =>
        ((c₁.program.append Wire.input c₂.program).lines (Fin.castAdd c₂.size h)).wires a =
          .gate g').card =
        (Finset.univ.filter fun a =>
          ((c₁.program.lines h).wires a).castAdd c₂.size = .gate g').card := by
    rw [Program.lines_append_castAdd]
    rfl
  have h₂ (h : Fin c₂.size) :
      (Finset.univ.filter fun a =>
        ((c₁.program.append Wire.input c₂.program).lines (Fin.natAdd c₁.size h)).wires a =
          .gate g').card =
        (Finset.univ.filter fun a =>
          Program.appendedWire (Wire.input : Fin n → Wire n c₁.size)
            ((c₂.program.lines h).wires a) = .gate g').card := by
    rw [Program.lines_append_natAdd]
    rfl
  have houts :
      (Finset.univ.filter fun o : Fin (m₁ + m₂) => d.outputs o = .gate g').card =
        (Finset.univ.filter fun o : Fin m₁ =>
          (c₁.outputs o).castAdd c₂.size = .gate g').card +
        (Finset.univ.filter fun o : Fin m₂ =>
          Program.appendedWire (Wire.input : Fin n → Wire n c₁.size)
            (c₂.outputs o) = .gate g').card := by
    simp only [Finset.card_filter, Fin.sum_univ_add, d, Fin.append_left, Fin.append_right,
      Function.comp_apply]
  dsimp only [d] at *
  simp only [h₁, h₂, houts]
  omega

private theorem gateFanout_append_castAdd {m₁ m₂ : ℕ} (c₁ : Circuit σ n m₁)
    (c₂ : Circuit σ n m₂) (g : Fin c₁.size) :
    (c₁.append c₂).gateFanout (Fin.castAdd c₂.size g) = c₁.gateFanout g := by
  rw [gateFanout_append_split,
    card_filter_wire_emb_eq c₁ (Wire.castAdd c₂.size) g
      (fun w => by cases w <;> simp [Fin.ext_iff]),
    card_filter_wire_emb_eq_zero c₂ (Program.appendedWire Wire.input) fun
      | .input _, h => nomatch h
      | .gate _, h =>
        (g.isLt.trans_le (Nat.le_add_right _ _)).ne (congrArg Fin.val (Wire.gate.inj h)).symm,
    add_zero]

private theorem gateFanout_append_natAdd {m₁ m₂ : ℕ} (c₁ : Circuit σ n m₁)
    (c₂ : Circuit σ n m₂) (g : Fin c₂.size) :
    (c₁.append c₂).gateFanout (Fin.natAdd c₁.size g) = c₂.gateFanout g := by
  rw [gateFanout_append_split,
    card_filter_wire_emb_eq_zero c₁ (Wire.castAdd c₂.size) fun
      | .input _, h => nomatch h
      | .gate j, h =>
        (j.isLt.trans_le (Nat.le_add_right _ _)).ne (congrArg Fin.val (Wire.gate.inj h)),
    card_filter_wire_emb_eq c₂ (Program.appendedWire Wire.input) g
      (fun w => by cases w <;> simp [Fin.ext_iff]),
    zero_add]

private theorem gateFanout_append_le_one {m₁ m₂ : ℕ} {c₁ : Circuit σ n m₁}
    {c₂ : Circuit σ n m₂} (hc₁ : ∀ g, c₁.gateFanout g ≤ 1) (hc₂ : ∀ g, c₂.gateFanout g ≤ 1) :
    ∀ g : Fin (c₁.append c₂).size, (c₁.append c₂).gateFanout g ≤ 1 :=
  Fin.addCases (m := c₁.size) (n := c₂.size)
    (fun g => (gateFanout_append_castAdd c₁ c₂ g).trans_le (hc₁ g))
    (fun g => (gateFanout_append_natAdd c₁ c₂ g).trans_le (hc₂ g))

private theorem gateFanout_pi_le_one {m : ℕ} (cs : Fin m → Circuit σ n 1)
    (hcs : ∀ j g, (cs j).gateFanout g ≤ 1) (g : Fin (Circuit.pi cs).size) :
    (Circuit.pi cs).gateFanout g ≤ 1 := by
  induction m with
  | zero => exact g.elim0
  | succ m ih =>
    exact gateFanout_append_le_one (ih (fun i => cs i.castSucc) fun i g => hcs i.castSucc g)
      (hcs (Fin.last m)) g

private theorem gateFanout_oneGate_comp_le_one (op : σ.Op) (c : Circuit σ n (σ.Arity op))
    (hc : ∀ g, c.gateFanout g ≤ 1) (g : Fin ((Circuit.oneGate op id).comp c).size) :
    ((Circuit.oneGate op id).comp c).gateFanout g ≤ 1 := by
  let line : Line σ n c.size :=
    Line.mapWires ⟨op, Wire.input⟩ (Program.appendedWire (g₂ := 0) c.outputs)
  let d : Circuit σ n 1 :=
    ⟨c.program.gate line, Program.appendedWire c.outputs ∘ fun _ => Wire.gate 0⟩
  have hout_eq (o : Fin 1) : d.outputs o = .gate (Fin.last c.size) :=
    congrArg Wire.gate (Fin.ext (Nat.add_zero c.size))
  change d.gateFanout g ≤ 1
  induction g using Fin.lastCases with
  | last =>
    rw [Circuit.gateFanout,
      Finset.sum_eq_zero fun h _ => Finset.card_eq_zero.2 <| Finset.filter_eq_empty_iff.2
        fun a _ heq => (Fin.le_last h).not_gt (d.program.lt_of_lines_wires_eq_gate h a _ heq),
      zero_add]
    exact (Finset.card_filter_le _ _).trans_eq (by simp)
  | cast g =>
    have hprev (h : Fin c.size) :
        (Finset.univ.filter fun a =>
            ((c.program.gate line).lines h.castSucc).wires a = .gate g.castSucc).card =
          (Finset.univ.filter fun a =>
            Wire.Renaming.castSucc ((c.program.lines h).wires a) = .gate g.castSucc).card := by
      rw [Program.lines_gate_castSucc]
      rfl
    have hlast :
        (Finset.univ.filter fun a =>
            ((c.program.gate line).lines (Fin.last c.size)).wires a = .gate g.castSucc).card =
          (Finset.univ.filter fun a =>
            Wire.Renaming.castSucc (c.outputs a) = .gate g.castSucc).card := by
      rw [Program.lines_gate_last]
      congr 1
      refine Finset.filter_congr fun a _ => ?_
      change Wire.Renaming.castSucc ((c.outputs a).castAdd 0) = _ ↔ _
      cases c.outputs a <;> rfl
    rw [Circuit.gateFanout, Fin.sum_univ_castSucc,
      Finset.card_eq_zero.2 <| Finset.filter_eq_empty_iff.2 fun o _ heq =>
        Fin.castSucc_ne_last g (Wire.gate.inj ((hout_eq o).symm.trans heq)).symm,
      add_zero]
    dsimp only [d]
    rw [hlast]
    simp only [hprev]
    rw [card_filter_wire_emb_eq c Wire.Renaming.castSucc g fun w => by
      cases w <;> simp [Wire.Renaming.castSucc, Fin.castSucc_inj]]
    exact hc g

/-- Every gate in `F.toCircuit` has syntactic consumer fan-out at most one. -/
theorem _root_.Cslib.Circuits.Formula.gateFanout_toCircuit_le_one (F : Formula σ n)
    (g : Fin F.toCircuit.size) : F.toCircuit.gateFanout g ≤ 1 := by
  induction F with
  | input i => exact g.elim0
  | gate op args ih =>
    exact gateFanout_oneGate_comp_le_one op (Circuit.pi fun a => (args a).toCircuit)
      (gateFanout_pi_le_one _ ih) g

/-- Compiling a formula to a circuit produces zero multi-fanout inner gates (`g_{≥2} = 0`). -/
@[simp] theorem multiFanoutSize_toCircuit (F : Formula σ n) :
    multiFanoutSize F.toCircuit = 0 :=
  multiFanoutSize_eq_zero_of_gateFanout_le_one F.gateFanout_toCircuit_le_one

/-- An active signal is *unit-fanout* when it is an inner gate of fan-out one. -/
@[expose] def IsUnitGateSignal (c : Circuit σ n m) : ActiveSignal c → Prop
  | .input _ _ => False
  | .gate g => fanout c ((.gate g : ActiveSignal c).toSignal) = 1

/-- Every unit-fanout inner gate has a two-element support `{.gate g, u}` with
`(.gate g).rank < u.rank`. -/
theorem exists_support_eq_pair_of_isUnitGateSignal {g : InnerGate c}
    (hg : IsUnitGateSignal c (.gate g)) :
    ∃ u : Node c, (Node.gate g).rank < u.rank ∧ support c (.gate g) = {Node.gate g, u} := by
  obtain ⟨u, t, ht, rfl⟩ := consumerNodes_nonempty ((.gate g : ActiveSignal c).toSignal)
  have hlt := rank_gate_lt_ownerNode ht
  have hne : (Node.gate g : Node c) ≠ ownerNode t := fun h => lt_irrefl _ (h ▸ hlt)
  refine ⟨ownerNode t, hlt, ?_⟩
  have hsub : ({Node.gate g, ownerNode t} : Set (Node c)) ⊆ support c (.gate g) :=
    pair_subset_iff.mpr ⟨mem_insert _ _, mem_insert_of_mem _ ⟨t, ht, rfl⟩⟩
  exact (eq_of_subset_of_ncard_le hsub
    ((ncard_support_gate_eq_two hg).trans_le (ncard_pair hne).symm.le) (toFinite _)).symm

/-- **Low-reuse incidence bound at fan-in two.** Subtracting the `2 |G₁|` incidences of fan-out-one
inner gates from `3 |InnerGate c| + m` bounds the remaining support sizes by
`|InnerGate c| + 2 · multiFanoutSize c + m`. -/
theorem sum_ncard_support_nonUnit_le [Fintype (ActiveSignal c)] [DecidablePred (IsUnitGateSignal c)]
    (hfan : c.FanInAtMost 2) :
    ∑ w : ActiveSignal c with ¬IsUnitGateSignal c w, (support c w).ncard ≤
      Nat.card (InnerGate c) + 2 * multiFanoutSize c + m := by
  have htot := sum_ncard_support_le_card_innerGate (r := 2) hfan
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (IsUnitGateSignal c)] at htot
  have hunit : ∑ w : ActiveSignal c with IsUnitGateSignal c w, (support c w).ncard =
      2 * (Finset.univ.filter (IsUnitGateSignal c)).card := by
    rw [Finset.sum_congr rfl (g := fun _ => 2) fun w hw => by
      cases w with
      | input _ _ => exact absurd (Finset.mem_filter.mp hw).2 id
      | gate g => exact ncard_support_gate_eq_two (Finset.mem_filter.mp hw).2]
    simp [mul_comm]
  have himg : ActiveSignal.gate '' (multiFanoutGates c)ᶜ =
      (Finset.univ.filter (IsUnitGateSignal c) : Set (ActiveSignal c)) := by
    ext (_ | g)
    · simp [IsUnitGateSignal]
    · have := fanout_pos ((.gate g : ActiveSignal c).toSignal)
      simp only [mem_image, mem_compl_iff, multiFanoutGates, mem_ofPred_eq, Finset.mem_coe,
        Finset.mem_filter, Finset.mem_univ, true_and, IsUnitGateSignal, ActiveSignal.gate.injEq,
        exists_eq_right]
      omega
  have hcard : (Finset.univ.filter (IsUnitGateSignal c)).card = (multiFanoutGates c)ᶜ.ncard := by
    rw [← ncard_coe_finset, ← himg, ncard_image_of_injective _ fun _ _ h => ActiveSignal.gate.inj h]
  have hpart := ncard_add_ncard_compl (multiFanoutGates c)
  rw [← multiFanoutSize] at hpart
  omega

/-! ### Signal frontiers and splicing across any node cut -/

variable (c) in
/-- **The signal frontier** of a node set `P`: the active signals whose support meets both `P` and
its complement. -/
@[expose] def signalFrontier (P : Set (Node c)) : Set (ActiveSignal c) :=
  {w : ActiveSignal c | (support c w ∩ P).Nonempty ∧ (support c w ∩ Pᶜ).Nonempty}

variable (c) in
/-- The inputs read by the nodes in `P`: reachable inputs whose support meets `P`. -/
@[expose] def nodeReadIn (P : Set (Node c)) : Set (Fin n) :=
  {i : Fin n | ∃ hi : Reach c (.input i), (support c (.input i hi) ∩ P).Nonempty}

variable (c) in
/-- The hyperedge cutwidth of a node layout `π`: the maximum size of `signalFrontier` along the
prefixes of `π`. -/
@[expose] noncomputable def signalWidth (π : Layout (Node c)) : ℕ :=
  (Finset.range (Nat.card (Node c) + 1)).sup fun t => (signalFrontier c (π.initial t)).ncard

@[simp] theorem signalFrontier_empty : signalFrontier c ∅ = ∅ := by
  ext w
  simp [signalFrontier]

@[simp] theorem signalFrontier_univ : signalFrontier c univ = ∅ := by
  ext w
  simp [signalFrontier]

@[simp] theorem nodeReadIn_empty : nodeReadIn c ∅ = ∅ := by
  ext i
  simp [nodeReadIn]

theorem nodeReadIn_univ : nodeReadIn c univ = {i : Fin n | Reach c (.input i)} := by
  ext i
  simp only [nodeReadIn, inter_univ, mem_ofPred_eq]
  exact ⟨fun ⟨hi, _⟩ => hi, fun hi => ⟨hi, support_nonempty (.input i hi)⟩⟩

private theorem trace_splice_of_mem_support {U : Type*} {I : Interpretation σ U}
    {P : Set (Node c)} {x y z : Fin n → U}
    (hcut : ∀ w ∈ signalFrontier c P, c.program.trace I x w.wire = c.program.trace I y w.wire)
    {w : ActiveSignal c} {u v : Node c} (hu : u ∈ support c w) (hv : v ∈ support c w)
    (hstep : (u ∈ P → c.program.trace I z w.wire = c.program.trace I x w.wire) ∧
      (u ∉ P → c.program.trace I z w.wire = c.program.trace I y w.wire)) :
    (v ∈ P → c.program.trace I z w.wire = c.program.trace I x w.wire) ∧
    (v ∉ P → c.program.trace I z w.wire = c.program.trace I y w.wire) := by
  refine ⟨fun hvP => ?_, fun hvPc => ?_⟩
  · by_cases huP : u ∈ P
    · exact hstep.1 huP
    · exact (hstep.2 huP).trans (hcut w ⟨⟨v, hv, hvP⟩, ⟨u, hu, huP⟩⟩).symm
  · by_cases huP : u ∈ P
    · exact (hstep.1 huP).trans (hcut w ⟨⟨u, hu, huP⟩, ⟨v, hv, hvPc⟩⟩)
    · exact hstep.2 huP

private theorem trace_consumer_splice_signalFrontier {U : Type*} (I : Interpretation σ U)
    {P : Set (Node c)} {x y z : Fin n → U}
    (hcut : ∀ w ∈ signalFrontier c P, c.program.trace I x w.wire = c.program.trace I y w.wire)
    (hzx : EqOn z x (nodeReadIn c P)) (hzy : EqOn z y (nodeReadIn c P)ᶜ) :
    ∀ (w : Wire n c.size) (hw : Reach c w),
      ∀ t : Consumer c, consumed t = ⟨w, hw⟩ →
        (ownerNode t ∈ P → c.program.trace I z w = c.program.trace I x w) ∧
        (ownerNode t ∉ P → c.program.trace I z w = c.program.trace I y w) := by
  classical
  refine c.program.wire_induction (fun i hi t ht => ?_) (fun g ih hg t ht => ?_)
  · have hmem : ownerNode t ∈ support c (.input i hi) := ⟨t, ht, rfl⟩
    refine ⟨fun hin => hzx ⟨hi, ownerNode t, hmem, hin⟩, fun hout => ?_⟩
    by_cases hhit : (support c (.input i hi) ∩ P).Nonempty
    · have hfront : ActiveSignal.input i hi ∈ signalFrontier c P :=
        ⟨hhit, ⟨ownerNode t, hmem, hout⟩⟩
      exact (hzx ⟨hi, hhit⟩).trans (hcut _ hfront)
    · exact hzy fun ⟨_, u, hu, huP⟩ => hhit ⟨u, hu, huP⟩
  · have hgate {v : Fin n → U} (harg : ∀ a, c.program.trace I z ((c.program.lines g).wires a) =
        c.program.trace I v ((c.program.lines g).wires a)) :
        c.program.trace I z (.gate g) = c.program.trace I v (.gate g) := by
      rw [Program.trace_gate, Program.trace_gate]
      exact congrArg _ (funext harg)
    by_cases ha0 : σ.Arity (c.program.lines g).op = 0
    · exact ⟨fun _ => hgate fun a => absurd a.isLt (by omega),
        fun _ => hgate fun a => absurd a.isLt (by omega)⟩
    · exact trace_splice_of_mem_support (w := .gate ⟨g, hg, ha0⟩) hcut (mem_insert _ _)
        (mem_insert_of_mem _ ⟨t, ht, rfl⟩)
        ⟨fun hin => hgate fun a => (ih a (.arg a hg) (.inl ⟨⟨g, a⟩, hg⟩) rfl).1 hin,
         fun hout => hgate fun a => (ih a (.arg a hg) (.inl ⟨⟨g, a⟩, hg⟩) rfl).2 hout⟩

/-- **Splicing outputs across a node cut.** If the runs of `c` on `x` and `y` agree on every wire
in `signalFrontier c P`, and `z` agrees with `x` on `nodeReadIn c P` and with `y` elsewhere, then
`c.eval I z o` equals `c.eval I x o` when `.output o ∈ P` and `c.eval I y o` when
`.output o ∉ P`. -/
theorem eval_splice_signalFrontier {U : Type*} (I : Interpretation σ U) {P : Set (Node c)}
    {x y z : Fin n → U}
    (hcut : ∀ w ∈ signalFrontier c P, c.program.trace I x w.wire = c.program.trace I y w.wire)
    (hzx : EqOn z x (nodeReadIn c P)) (hzy : EqOn z y (nodeReadIn c P)ᶜ) :
    ∀ o : Fin m, (Node.output o ∈ P → c.eval I z o = c.eval I x o) ∧
      (Node.output o ∉ P → c.eval I z o = c.eval I y o) := fun o =>
  trace_consumer_splice_signalFrontier I hcut hzx hzy (c.outputs o) (.output o) (.inr o) rfl

/-- **Splicing inner-gate wires across a node cut.** Under the same splicing hypotheses, every
reachable inner gate `g` evaluates on `z` to its value on `x` when `.gate g ∈ P` and to its value on
`y` when `.gate g ∉ P`. -/
theorem trace_gate_splice_signalFrontier {U : Type*} (I : Interpretation σ U) {P : Set (Node c)}
    {x y z : Fin n → U}
    (hcut : ∀ w ∈ signalFrontier c P, c.program.trace I x w.wire = c.program.trace I y w.wire)
    (hzx : EqOn z x (nodeReadIn c P)) (hzy : EqOn z y (nodeReadIn c P)ᶜ) (g : InnerGate c) :
    (Node.gate g ∈ P → c.program.trace I z (ActiveSignal.gate g).wire =
      c.program.trace I x (ActiveSignal.gate g).wire) ∧
    (Node.gate g ∉ P → c.program.trace I z (ActiveSignal.gate g).wire =
      c.program.trace I y (ActiveSignal.gate g).wire) := by
  obtain ⟨_, t, ht, rfl⟩ := consumerNodes_nonempty ((.gate g : ActiveSignal c).toSignal)
  exact trace_splice_of_mem_support (w := .gate g) hcut (mem_insert_of_mem _ ⟨t, ht, rfl⟩)
    (mem_insert _ _)
    (trace_consumer_splice_signalFrontier I hcut hzx hzy _ (ActiveSignal.gate g).reach t ht)

end Supports

/-! ### Post-layout Steiner multigraph and constraint network -/

section Steiner

variable {σ : Signature} {n m : ℕ}

open Classical in
private noncomputable def supportPositions (c : Circuit σ n m) (π : Layout (Node c))
    (w : ActiveSignal c) : Finset (Fin (Nat.card (Node c))) :=
  (toFinite (π '' support c w)).toFinset

private theorem card_supportPositions (c : Circuit σ n m) (π : Layout (Node c))
    (w : ActiveSignal c) : (supportPositions c π w).card = (support c w).ncard := by
  rw [supportPositions, ← ncard_eq_toFinset_card _ (toFinite _),
    ncard_image_of_injective _ π.injective]

private noncomputable def supportEmb (c : Circuit σ n m) (π : Layout (Node c))
    (w : ActiveSignal c) : Fin (support c w).ncard ↪o Fin (Nat.card (Node c)) :=
  (supportPositions c π w).orderEmbOfFin (card_supportPositions c π w)

/-- The `k`-th node of `support c w` in increasing `π`-order. -/
noncomputable def supportNode (c : Circuit σ n m) (π : Layout (Node c)) (w : ActiveSignal c)
    (k : Fin (support c w).ncard) : Node c :=
  π.symm (supportEmb c π w k)

private theorem pi_supportNode (c : Circuit σ n m) (π : Layout (Node c)) (w : ActiveSignal c)
    (k : Fin (support c w).ncard) : π (supportNode c π w k) = supportEmb c π w k :=
  π.apply_symm_apply _

theorem supportNode_mem (c : Circuit σ n m) (π : Layout (Node c)) (w : ActiveSignal c)
    (k : Fin (support c w).ncard) : supportNode c π w k ∈ support c w := by
  obtain ⟨u, hu, hpi⟩ := (Finite.mem_toFinset _).mp
    (Finset.orderEmbOfFin_mem (supportPositions c π w) (card_supportPositions c π w) k)
  simpa only [supportNode, supportEmb, ← hpi, π.symm_apply_apply] using hu

private theorem supportNode_injective (c : Circuit σ n m) (π : Layout (Node c))
    (w : ActiveSignal c) : Function.Injective (supportNode c π w) :=
  π.symm.injective.comp (supportEmb c π w).injective

theorem pi_supportNode_lt_iff {c : Circuit σ n m} {π : Layout (Node c)} {w : ActiveSignal c}
    {j k : Fin (support c w).ncard} :
    π (supportNode c π w j) < π (supportNode c π w k) ↔ j < k := by
  rw [pi_supportNode, pi_supportNode]
  exact (supportEmb c π w).lt_iff_lt

theorem pi_supportNode_le_iff {c : Circuit σ n m} {π : Layout (Node c)} {w : ActiveSignal c}
    {j k : Fin (support c w).ncard} :
    π (supportNode c π w j) ≤ π (supportNode c π w k) ↔ j ≤ k := by
  rw [pi_supportNode, pi_supportNode]
  exact (supportEmb c π w).le_iff_le

private theorem mem_range_supportEmb {c : Circuit σ n m} (π : Layout (Node c))
    {w : ActiveSignal c} {u : Node c} (hu : u ∈ support c w) :
    π u ∈ range (supportEmb c π w) := by
  rw [supportEmb, Finset.range_orderEmbOfFin, supportPositions, Finite.coe_toFinset]
  exact ⟨u, hu, rfl⟩

/-- Index of `u ∈ support c w` in increasing `π`-order. -/
private noncomputable def supportIndex {c : Circuit σ n m} (π : Layout (Node c))
    {w : ActiveSignal c} {u : Node c} (hu : u ∈ support c w) : Fin (support c w).ncard :=
  (mem_range_supportEmb π hu).choose

private theorem supportNode_supportIndex {c : Circuit σ n m} (π : Layout (Node c))
    {w : ActiveSignal c} {u : Node c} (hu : u ∈ support c w) :
    supportNode c π w (supportIndex π hu) = u := by
  apply π.injective
  rw [pi_supportNode]
  exact (mem_range_supportEmb π hu).choose_spec

/-- An edge of the post-layout Steiner path of `w`: joins consecutive elements `j` and `j + 1` of
`support c w` in `π`-order. -/
abbrev SteinerEdge (c : Circuit σ n m) : Type :=
  Σ w : ActiveSignal c, Fin ((support c w).ncard - 1)

instance (c : Circuit σ n m) : Finite (SteinerEdge c) := inferInstance

/-- Source of a Steiner edge: `j`-th support node of its signal. -/
private noncomputable def steinerSrc (c : Circuit σ n m) (π : Layout (Node c)) :
    SteinerEdge c → Node c
  | ⟨w, ⟨j, hj⟩⟩ => supportNode c π w ⟨j, by omega⟩

/-- Target of a Steiner edge: `(j + 1)`-st support node of its signal. -/
private noncomputable def steinerTgt (c : Circuit σ n m) (π : Layout (Node c)) :
    SteinerEdge c → Node c
  | ⟨w, ⟨j, hj⟩⟩ => supportNode c π w ⟨j + 1, by omega⟩

/-- **The post-layout Steiner multigraph** on `Node c`. -/
noncomputable def steinerGraph (c : Circuit σ n m) (π : Layout (Node c)) :
    Multigraph (Node c) (SteinerEdge c) where
  src := steinerSrc c π
  tgt := steinerTgt c π

section GraphProps

variable {c : Circuit σ n m} {π : Layout (Node c)}

private theorem pi_steinerSrc_lt_tgt (e : SteinerEdge c) :
    π (steinerSrc c π e) < π (steinerTgt c π e) := by
  rcases e with ⟨w, ⟨j, hj⟩⟩
  rw [steinerSrc, steinerTgt, pi_supportNode_lt_iff]
  exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self j)

theorem steinerGraph_loopless : (steinerGraph c π).Loopless := by
  intro e h
  exact (ne_of_lt (pi_steinerSrc_lt_tgt e)) (congrArg π h)

private theorem steinerSrc_mem_support (e : SteinerEdge c) :
    steinerSrc c π e ∈ support c e.1 := by
  rcases e with ⟨w, ⟨j, hj⟩⟩
  exact supportNode_mem c π w _

private theorem steinerTgt_mem_support (e : SteinerEdge c) :
    steinerTgt c π e ∈ support c e.1 := by
  rcases e with ⟨w, ⟨j, hj⟩⟩
  exact supportNode_mem c π w _

/-- A Steiner edge crosses `π.initial t` iff `t` separates its two consecutive `π`-positions. -/
private theorem mem_frontier_steinerGraph_iff {t : ℕ} {e : SteinerEdge c} :
    e ∈ (steinerGraph c π).frontier π t ↔
      (π (steinerSrc c π e) : ℕ) < t ∧ t ≤ (π (steinerTgt c π e) : ℕ) := by
  have hlt : (π (steinerSrc c π e) : ℕ) < (π (steinerTgt c π e) : ℕ) :=
    Fin.lt_def.mp (pi_steinerSrc_lt_tgt e)
  simp only [Multigraph.frontier, Multigraph.mem_edgeCut, Layout.mem_initial, steinerGraph]
  omega

/-- At most one Steiner edge of any given signal crosses `π.initial t`. -/
private theorem steinerEdge_eq_of_mem_frontier {t : ℕ} {e₁ e₂ : SteinerEdge c}
    (h₁ : e₁ ∈ (steinerGraph c π).frontier π t) (h₂ : e₂ ∈ (steinerGraph c π).frontier π t)
    (hw : e₁.1 = e₂.1) : e₁ = e₂ := by
  obtain ⟨w, j₁⟩ := e₁
  obtain ⟨_, j₂⟩ := e₂
  cases hw
  rw [mem_frontier_steinerGraph_iff] at h₁ h₂
  suffices j₁.val = j₂.val from Sigma.ext rfl (heq_of_eq (Fin.ext this))
  have hmono {a b : Fin ((support c w).ncard - 1)} (hab : a.val < b.val) :
      (π (supportNode c π w ⟨a.val + 1, by omega⟩) : ℕ) ≤
        (π (supportNode c π w ⟨b.val, by omega⟩) : ℕ) :=
    Fin.le_iff_val_le_val.mp <|
      (pi_supportNode_le_iff (c := c) (π := π)).mpr (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hab))
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h <;> have := hmono h <;>
    dsimp [steinerSrc, steinerTgt] at h₁ h₂ <;> omega

/-- **Exact frontier equivalence.** The edges of `steinerGraph c π` crossing `π.initial t`
correspond bijectively to `signalFrontier c (π.initial t)`. -/
theorem ncard_frontier_steinerGraph_eq (t : ℕ) :
    ((steinerGraph c π).frontier π t).ncard = (signalFrontier c (π.initial t)).ncard := by
  have himg : Sigma.fst '' (steinerGraph c π).frontier π t = signalFrontier c (π.initial t) := by
    ext w
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨h₁, h₂⟩ := mem_frontier_steinerGraph_iff.mp he
      exact ⟨⟨steinerSrc c π e, steinerSrc_mem_support e, h₁⟩,
        ⟨steinerTgt c π e, steinerTgt_mem_support e, not_lt.mpr h₂⟩⟩
    · rintro ⟨⟨u, hu, huP⟩, ⟨v, hv, hvPc⟩⟩
      have hvP : t ≤ (π v : ℕ) := not_lt.mp hvPc
      let S : Finset (Fin (support c w).ncard) :=
        Finset.univ.filter fun j => (π (supportNode c π w j) : ℕ) < t
      have hSne : S.Nonempty := ⟨supportIndex π hu, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rwa [supportNode_supportIndex π hu]⟩⟩
      set j := S.max' hSne
      have hj_lt : (π (supportNode c π w j) : ℕ) < t := (Finset.mem_filter.mp (S.max'_mem hSne)).2
      have hjv : j < supportIndex π hv := (pi_supportNode_lt_iff (c := c) (π := π)).mp <| by
        rw [supportNode_supportIndex π hv]
        exact Fin.lt_def.mpr (hj_lt.trans_le hvP)
      have hj1 : j.val + 1 < (support c w).ncard :=
        Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hjv) (supportIndex π hv).isLt
      have hj1_ge : t ≤ (π (supportNode c π w ⟨j.val + 1, hj1⟩) : ℕ) := by
        by_contra! hlt'
        exact (Fin.le_iff_val_le_val.mp (S.le_max' ⟨j.val + 1, hj1⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩))).not_gt (Nat.lt_succ_self j.val)
      exact ⟨⟨w, ⟨j.val, by omega⟩⟩, mem_frontier_steinerGraph_iff.mpr ⟨hj_lt, hj1_ge⟩, rfl⟩
  rw [← himg]
  exact (InjOn.ncard_image fun _ h₁ _ h₂ hw => steinerEdge_eq_of_mem_frontier h₁ h₂ hw).symm

/-- The layout width of `steinerGraph c π` along `π` equals `signalWidth c π`. -/
theorem width_steinerGraph_eq : (steinerGraph c π).width π = signalWidth c π := by
  apply le_antisymm
  · refine ((steinerGraph c π).width_le_iff π).mpr fun t => ?_
    rcases le_or_gt t (Nat.card (Node c)) with ht | ht
    · rw [ncard_frontier_steinerGraph_eq]
      exact Finset.le_sup (f := fun s => (signalFrontier c (π.initial s)).ncard)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))
    · rw [(steinerGraph c π).frontier_of_card_le π ht.le, ncard_empty]
      exact Nat.zero_le _
  · refine Finset.sup_le fun t _ => ?_
    rw [← ncard_frontier_steinerGraph_eq]
    exact (steinerGraph c π).ncard_frontier_le_width π t

/-- Each node has degree at most `2 (r + 1)` in `steinerGraph c π`. -/
theorem maxDegreeLE_steinerGraph {r : ℕ} (hfan : c.FanInAtMost r) :
    (steinerGraph c π).MaxDegreeLE (2 * (r + 1)) := by
  intro u
  classical
  let φ : {e : SteinerEdge c // e ∈ (steinerGraph c π).incidenceSet u} →
      {w : ActiveSignal c // u ∈ support c w} × Bool :=
    fun ⟨e, he⟩ =>
      if hs : steinerSrc c π e = u then (⟨e.1, hs ▸ steinerSrc_mem_support e⟩, false)
      else (⟨e.1, he.resolve_left hs ▸ steinerTgt_mem_support e⟩, true)
  have hinj : Function.Injective φ := by
    rintro ⟨⟨w₁, j₁⟩, he₁⟩ ⟨⟨w₂, j₂⟩, he₂⟩ h
    dsimp only [φ] at h
    split_ifs at h with hs₁ hs₂ hs₂
    · cases Subtype.mk.inj (Prod.mk.inj h).1
      exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext
        (Fin.mk.inj (supportNode_injective c π w₁ (hs₁.trans hs₂.symm))))))
    · cases (Prod.mk.inj h).2
    · cases (Prod.mk.inj h).2
    · cases Subtype.mk.inj (Prod.mk.inj h).1
      exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.succ.inj (Fin.mk.inj
        (supportNode_injective c π w₁
          ((he₁.resolve_left hs₁).trans (he₂.resolve_left hs₂).symm)))))))
  rw [← Nat.card_coe_set_eq]
  refine (Nat.card_le_card_of_injective φ hinj).trans ?_
  have hcoe : Nat.card {w : ActiveSignal c // u ∈ support c w} =
      {w : ActiveSignal c | u ∈ support c w}.ncard :=
    Nat.card_coe_set_eq {w : ActiveSignal c | u ∈ support c w}
  rw [Nat.card_prod, hcoe, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  have := ncard_activeSignal_mem_support_le hfan u
  omega

end GraphProps

/-! ### The Steiner constraint network -/

section Network

variable {U : Type*}

open Classical in
/-- Each reachable input `i` is read at the first node of its support in `π`-order. -/
private noncomputable def steinerSite (c : Circuit σ n m) (π : Layout (Node c)) (i : Fin n) :
    Option (Node c) :=
  if hi : Reach c (.input i) then
    some (supportNode c π (.input i hi) ⟨0, (ncard_pos (toFinite _)).mpr
      (support_nonempty (.input i hi))⟩)
  else none

/-- Canonical incident Steiner edge of `w` at `u ∈ support c w` when `2 ≤ |support c w|`. -/
private noncomputable def canonicalEdge {c : Circuit σ n m} (π : Layout (Node c))
    {w : ActiveSignal c} {u : Node c} (hu : u ∈ support c w)
    (h2 : 2 ≤ (support c w).ncard) : SteinerEdge c :=
  let idx := supportIndex π hu
  if idx.val = 0 then ⟨w, ⟨0, by omega⟩⟩ else ⟨w, ⟨idx.val - 1, by have := idx.isLt; omega⟩⟩

private theorem canonicalEdge_fst {c : Circuit σ n m} (π : Layout (Node c))
    {w : ActiveSignal c} {u : Node c} (hu : u ∈ support c w)
    (h2 : 2 ≤ (support c w).ncard) : (canonicalEdge π hu h2).1 = w := by
  unfold canonicalEdge
  dsimp only
  split_ifs <;> rfl

private theorem canonicalEdge_incident {c : Circuit σ n m} (π : Layout (Node c))
    {w : ActiveSignal c} {u : Node c} (hu : u ∈ support c w)
    (h2 : 2 ≤ (support c w).ncard) :
    (steinerGraph c π).src (canonicalEdge π hu h2) = u ∨
      (steinerGraph c π).tgt (canonicalEdge π hu h2) = u := by
  unfold canonicalEdge
  dsimp only
  split_ifs with h0
  · exact Or.inl ((congrArg (supportNode c π w) (Fin.ext h0.symm)).trans
      (supportNode_supportIndex π hu))
  · exact Or.inr ((congrArg (supportNode c π w) (Fin.ext (Nat.sub_add_cancel
      (Nat.pos_of_ne_zero h0)))).trans (supportNode_supportIndex π hu))

open Classical in
/-- Value read for a reachable wire `w` at node `u` when `u` consumes `w` (or is `w`). -/
private noncomputable def wireValAt (c : Circuit σ n m) (I : Interpretation σ U)
    (π : Layout (Node c)) (u : Node c) (x : Fin n → U) (α : SteinerEdge c → U)
    (w : Wire n c.size) (hw : Reach c w) (hu : ∀ aw : ActiveSignal c, aw.wire = w →
      u ∈ support c aw) : U :=
  match w with
  | .input i =>
    let aw : ActiveSignal c := .input i hw
    if h2 : 2 ≤ (support c aw).ncard then α (canonicalEdge π (hu aw rfl) h2) else x i
  | .gate g =>
    if ha0 : σ.Arity (c.program.lines g).op = 0 then
      I (c.program.lines g).op fun a => absurd a.isLt (by omega)
    else
      let aw : ActiveSignal c := .gate ⟨g, hw, ha0⟩
      α (canonicalEdge π (hu aw rfl) (two_le_ncard_support_gate ⟨g, hw, ha0⟩))

/-- Local constraint at node `u` of `steinerNetwork`:
1. All Steiner edges of the same signal incident to `u` agree with `canonicalEdge`.
2. Any input read at `u` (`steinerSite c π i = some u`) matches `x i` on its outgoing edge.
3. Gate nodes evaluate their operation; output nodes check membership in `Acc o`. -/
private def SteinerConstraint (c : Circuit σ n m) (I : Interpretation σ U) (Acc : Fin m → Set U)
    (π : Layout (Node c)) (u : Node c) (x : Fin n → U) (α : SteinerEdge c → U) : Prop :=
  (∀ e : SteinerEdge c, (steinerSrc c π e = u ∨ steinerTgt c π e = u) →
    ∀ (hu : u ∈ support c e.1) (h2 : 2 ≤ (support c e.1).ncard),
      α e = α (canonicalEdge π hu h2)) ∧
  (∀ (i : Fin n) (hi : Reach c (.input i)),
    steinerSite c π i = some u →
    ∀ (hu : u ∈ support c (.input i hi)) (h2 : 2 ≤ (support c (.input i hi)).ncard),
      α (canonicalEdge π hu h2) = x i) ∧
  match u with
  | .gate (⟨gIdx, hgReach, hgArity⟩) =>
    let g : InnerGate c := ⟨gIdx, hgReach, hgArity⟩
    α (canonicalEdge π (gate_mem_support g) (two_le_ncard_support_gate g)) =
      I (c.program.lines gIdx).op fun a =>
        wireValAt c I π (.gate g) x α ((c.program.lines gIdx).wires a) (.arg a hgReach)
          fun aw haw => by
            let sl : Consumer c := .inl ⟨⟨gIdx, a⟩, hgReach⟩
            have hcons : consumed sl = aw.toSignal := Subtype.ext haw.symm
            cases aw with
            | input i hi => exact ⟨sl, hcons, rfl⟩
            | gate g' => exact mem_insert_of_mem _ ⟨sl, hcons, rfl⟩
  | .output o =>
    wireValAt c I π (.output o) x α (c.outputs o) (.output o) (fun aw haw => by
      have hcons : consumed (.inr o : Consumer c) = aw.toSignal := Subtype.ext haw.symm
      cases aw with
      | input i hi => exact ⟨.inr o, hcons, rfl⟩
      | gate g' => exact mem_insert_of_mem _ ⟨.inr o, hcons, rfl⟩) ∈ Acc o

private theorem wireValAt_congr {c : Circuit σ n m} {I : Interpretation σ U}
    {π : Layout (Node c)} {u : Node c} {x x' : Fin n → U} {α α' : SteinerEdge c → U}
    (hx : ∀ i, steinerSite c π i = some u → x i = x' i)
    (hα : ∀ e, (steinerGraph c π).src e = u ∨ (steinerGraph c π).tgt e = u → α e = α' e)
    (w : Wire n c.size) (hw : Reach c w)
    (hu : ∀ aw : ActiveSignal c, aw.wire = w → u ∈ support c aw) :
    wireValAt c I π u x α w hw hu = wireValAt c I π u x' α' w hw hu := by
  cases w with
  | input i =>
    dsimp only [wireValAt]
    split_ifs with h2
    · exact hα _ (canonicalEdge_incident π _ _)
    · refine hx i ?_
      simp only [steinerSite, hw, ↓reduceDIte, Option.some.injEq]
      have : Subsingleton (Fin (support c (.input i hw)).ncard) :=
        Fin.subsingleton_iff_le_one.mpr (by omega)
      exact (congrArg (supportNode c π _)
        (Subsingleton.elim _ (supportIndex π (hu (.input i hw) rfl)))).trans
        (supportNode_supportIndex π _)
  | gate g =>
    dsimp only [wireValAt]
    split_ifs with ha0
    · rfl
    · exact hα _ (canonicalEdge_incident π _ _)

/-- **The post-layout Steiner constraint network** of `c` along `π : Layout (Node c)`. -/
noncomputable def steinerNetwork (c : Circuit σ n m) (I : Interpretation σ U)
    (Acc : Fin m → Set U) (π : Layout (Node c)) : Network U (Fin n) (Node c) (SteinerEdge c) where
  toMultigraph := steinerGraph c π
  site := steinerSite c π
  Constraint := SteinerConstraint c I Acc π
  constraint_congr u x x' α α' hx hα h := by
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨fun e he hu h2' => ?_, fun i hi hs hu h2' => ?_, ?_⟩
    · rw [← hα e he, ← hα _ (canonicalEdge_incident π hu h2')]
      exact h1 e he hu h2'
    · rw [← hα _ (canonicalEdge_incident π hu h2'), ← hx i hs]
      exact h2 i hi hs hu h2'
    · cases u with
      | gate g =>
        dsimp only at h3 ⊢
        rw [← hα _ (canonicalEdge_incident π _ _), h3]
        exact congrArg _ (funext fun a => wireValAt_congr hx hα _ _ _)
      | output o =>
        dsimp only at h3 ⊢
        rwa [← wireValAt_congr hx hα _ _ _]

variable {c : Circuit σ n m} {I : Interpretation σ U} {Acc : Fin m → Set U} {π : Layout (Node c)}

@[simp] theorem steinerNetwork_toMultigraph :
    (steinerNetwork c I Acc π).toMultigraph = steinerGraph c π := by
  unfold steinerNetwork
  rfl

private theorem steinerSite_eq_some {i : Fin n} {u : Node c} (h : steinerSite c π i = some u) :
    ∃ hi : Reach c (.input i), u ∈ support c (.input i hi) := by
  unfold steinerSite at h
  split_ifs at h with hi
  exact ⟨hi, Option.some.inj h ▸ supportNode_mem c π (.input i hi) _⟩

/-- The inputs read by `steinerNetwork` are the reachable inputs. -/
theorem read_steinerNetwork :
    (steinerNetwork c I Acc π).read = {i : Fin n | Reach c (.input i)} := by
  ext i
  change (∃ u : Node c, u ∈ univ ∧ steinerSite c π i = some u) ↔ Reach c (.input i)
  refine ⟨fun ⟨_, _, hu⟩ => (steinerSite_eq_some hu).1, fun hi =>
    ⟨supportNode c π (.input i hi) ⟨0, (ncard_pos (toFinite _)).mpr (support_nonempty _)⟩,
      mem_univ _, by simp [steinerSite, hi]⟩⟩

/-- The inputs read in `π.initial t` by `steinerNetwork` equal `nodeReadIn c (π.initial t)`. -/
theorem readIn_steinerNetwork_initial (t : ℕ) :
    (steinerNetwork c I Acc π).readIn (π.initial t) = nodeReadIn c (π.initial t) := by
  ext i
  change (∃ u : Node c, (π u : ℕ) < t ∧ steinerSite c π i = some u) ↔
    ∃ hi : Reach c (.input i), (support c (.input i hi) ∩ π.initial t).Nonempty
  constructor
  · rintro ⟨u, hut, hs⟩
    obtain ⟨hi, hmem⟩ := steinerSite_eq_some hs
    exact ⟨hi, u, hmem, hut⟩
  · rintro ⟨hi, u, hu, hut⟩
    have h0 : 0 < (support c (.input i hi)).ncard :=
      (ncard_pos (toFinite _)).mpr (support_nonempty (.input i hi))
    refine ⟨supportNode c π (.input i hi) ⟨0, h0⟩, ?_, by simp [steinerSite, hi]⟩
    have hle := (pi_supportNode_le_iff (c := c) (π := π) (w := .input i hi)
      (j := ⟨0, h0⟩) (k := supportIndex π hu)).mpr (Fin.mk_le_mk.mpr (Nat.zero_le _))
    rw [supportNode_supportIndex π hu] at hle
    exact (Fin.le_iff_val_le_val.mp hle).trans_lt hut

/-- Each node reads at most `max r 1` inputs in `steinerNetwork` when `c.FanInAtMost r`. -/
theorem ncard_readAt_steinerNetwork_le {r : ℕ} (hfan : c.FanInAtMost r) (u : Node c) :
    ((steinerNetwork c I Acc π).readAt u).ncard ≤ max r 1 := by
  cases u with
  | output o =>
    refine ((ncard_le_one (toFinite _)).mpr fun i₁ h₁ i₂ h₂ => ?_).trans (le_max_right r 1)
    obtain ⟨r₁, m₁⟩ := steinerSite_eq_some h₁
    obtain ⟨r₂, m₂⟩ := steinerSite_eq_some h₂
    exact ActiveSignal.input.inj ((ncard_le_one (toFinite _)).mp
      (ncard_activeSignal_mem_support_output_le o) (.input i₁ r₁) m₁ (.input i₂ r₂) m₂)
  | gate g =>
    have hsub : Wire.input '' (steinerNetwork c I Acc π).readAt (.gate g) ⊆
        range (c.program.lines g.val).wires := by
      rintro _ ⟨i, hi, rfl⟩
      obtain ⟨_, ⟨⟨h, a⟩, _⟩ | _, ht, ho⟩ := steinerSite_eq_some hi
      · obtain rfl : h = g.val := congrArg Subtype.val (Node.gate.inj ho)
        exact ⟨a, congrArg Subtype.val ht⟩
      · cases ho
    rw [← ncard_image_of_injective _ fun _ _ => Wire.input.inj]
    refine ((ncard_le_ncard hsub (toFinite _)).trans ?_).trans
      ((Program.fanInAtMost_iff.mp hfan g.val).trans (le_max_left r 1))
    rw [← image_univ]
    exact (ncard_image_le (toFinite _)).trans_eq (by simp)

/-- In a satisfying assignment of `steinerNetwork`, all Steiner edges of `w` carry the value at
node `0` of `support c w`. -/
private theorem steiner_edge_eq_zero {x : Fin n → U} {α : SteinerEdge c → U}
    (hα : (steinerNetwork c I Acc π).Satisfies x α) (w : ActiveSignal c) :
    ∀ (j : ℕ) (hj : j + 1 < (support c w).ncard),
      α ⟨w, ⟨j, by omega⟩⟩ = α ⟨w, ⟨0, by omega⟩⟩
  | 0, _ => rfl
  | j + 1, hj => by
    have hu := supportNode_mem c π w ⟨j + 1, by omega⟩
    obtain ⟨h1, -, -⟩ := hα (supportNode c π w ⟨j + 1, by omega⟩)
    exact ((h1 ⟨w, ⟨j + 1, by omega⟩⟩ (Or.inl rfl) hu (by dsimp only; omega)).trans
      (h1 ⟨w, ⟨j, by omega⟩⟩ (Or.inr rfl) hu (by dsimp only; omega)).symm).trans
      (steiner_edge_eq_zero hα w j (by omega))

/-- Every edge of `w` in a satisfying assignment carries `c.program.trace I x w.wire`. -/
private theorem steiner_eq_trace {x : Fin n → U} {α : SteinerEdge c → U}
    (hα : (steinerNetwork c I Acc π).Satisfies x α) :
    ∀ e : SteinerEdge c, α e = c.program.trace I x e.1.wire := by
  have hconst (e₁ e₂ : SteinerEdge c) (hw : e₁.1 = e₂.1) : α e₁ = α e₂ := by
    obtain ⟨w, j₁⟩ := e₁
    obtain ⟨_, j₂⟩ := e₂
    cases hw
    exact (steiner_edge_eq_zero hα w j₁.val (by omega)).trans
      (steiner_edge_eq_zero hα w j₂.val (by omega)).symm
  have hval : ∀ (w : Wire n c.size) (hw : Reach c w),
      (∀ u (hu : ∀ aw : ActiveSignal c, aw.wire = w → u ∈ support c aw),
        wireValAt c I π u x α w hw hu = c.program.trace I x w) ∧
      (∀ e : SteinerEdge c, e.1.wire = w → α e = c.program.trace I x w) := by
    refine c.program.wire_induction (fun i hi => ?_) (fun g ih hg => ?_)
    · have hed (e : SteinerEdge c) (he : e.1.wire = .input i) : α e = x i := by
        obtain ⟨aw, j⟩ := e
        obtain rfl : aw = .input i hi := ActiveSignal.toSignal_injective (Subtype.ext he)
        have h2 : 2 ≤ (support c (.input i hi)).ncard :=
          Nat.succ_le_of_lt (Nat.lt_of_sub_pos (Nat.zero_lt_of_lt j.isLt))
        let u0 := supportNode c π (.input i hi) ⟨0, by omega⟩
        have hu0 : u0 ∈ support c (.input i hi) := supportNode_mem c π _ _
        obtain ⟨-, h2_in, -⟩ := hα u0
        exact (hconst ⟨.input i hi, j⟩ (canonicalEdge π hu0 h2)
          (canonicalEdge_fst π hu0 h2).symm).trans
          (h2_in i hi (by simp [steinerSite, hi, u0]) hu0 h2)
      refine ⟨fun u hu => ?_, hed⟩
      dsimp only [wireValAt]
      split_ifs with h2
      · exact hed _ (congrArg ActiveSignal.wire (canonicalEdge_fst π (hu (.input i hi) rfl) h2))
      · rfl
    · by_cases ha0 : σ.Arity (c.program.lines g).op = 0
      · refine ⟨fun _ _ => ?_, fun ⟨aw, _⟩ haw => ?_⟩
        · simp only [wireValAt, ha0, ↓reduceDIte, Program.trace_gate]
          exact congrArg _ (funext fun a => absurd a.isLt (by omega))
        · cases aw with
          | input _ _ => cases haw
          | gate g' =>
            cases Wire.gate.inj haw
            exact absurd ha0 g'.property.2
      · let ig : InnerGate c := ⟨g, hg, ha0⟩
        have h2 := two_le_ncard_support_gate ig
        obtain ⟨-, -, h3⟩ := hα (.gate ig)
        dsimp only at h3
        have htrace_g : α (canonicalEdge π (gate_mem_support ig) h2) =
            c.program.trace I x (.gate g) := by
          rw [h3, Program.trace_gate]
          exact congrArg _ (funext fun a => (ih a (.arg a hg)).1 _ _)
        have hed (e : SteinerEdge c) (he : e.1.wire = .gate g) :
            α e = c.program.trace I x (.gate g) := by
          have hw : e.1 = .gate ig := ActiveSignal.toSignal_injective (Subtype.ext he)
          exact (hconst e (canonicalEdge π (gate_mem_support ig) h2)
            (hw.trans (canonicalEdge_fst π _ h2).symm)).trans htrace_g
        refine ⟨fun u hu => ?_, hed⟩
        simp only [wireValAt, ha0, ↓reduceDIte]
        exact hed _ (congrArg ActiveSignal.wire (canonicalEdge_fst π (hu (.gate ig) rfl) h2))
  exact fun e => (hval e.1.wire e.1.reach).2 e rfl

private theorem wireValAt_trace (u : Node c) (x : Fin n → U) (w : Wire n c.size)
    (hw : Reach c w) (hu : ∀ aw : ActiveSignal c, aw.wire = w → u ∈ support c aw) :
    wireValAt c I π u x (fun e => c.program.trace I x e.1.wire) w hw hu =
      c.program.trace I x w := by
  cases w with
  | input i =>
    dsimp only [wireValAt]
    split_ifs <;> simp [canonicalEdge_fst, Program.trace, ActiveSignal.wire]
  | gate g =>
    dsimp only [wireValAt]
    split_ifs with ha0
    · rw [Program.trace_gate]
      exact congrArg _ (funext fun a => absurd a.isLt (by omega))
    · simp [canonicalEdge_fst, ActiveSignal.wire]

/-- The circuit trace values satisfy `steinerNetwork` when every output lies in `Acc o`. -/
theorem satisfies_steinerNetwork_trace {x : Fin n → U} (hx : ∀ o, c.eval I x o ∈ Acc o) :
    (steinerNetwork c I Acc π).Satisfies x fun e => c.program.trace I x e.1.wire := by
  intro u
  refine ⟨fun e _ hu h2 => congrArg (fun aw : ActiveSignal c => c.program.trace I x aw.wire)
      (canonicalEdge_fst π hu h2).symm,
    fun _ _ _ hu h2 => congrArg (fun aw : ActiveSignal c => c.program.trace I x aw.wire)
      (canonicalEdge_fst π hu h2), ?_⟩
  cases u with
  | gate g =>
    dsimp only
    rw [canonicalEdge_fst, show (ActiveSignal.gate g).wire = .gate g.val from rfl,
      Program.trace_gate]
    exact congrArg _ (funext fun a => (wireValAt_trace _ _ _ _ _).symm)
  | output o =>
    dsimp only
    rw [wireValAt_trace]
    exact hx o

/-- **Exactness of `steinerNetwork`.** -/
theorem satisfies_steinerNetwork_iff {x : Fin n → U} {α : SteinerEdge c → U} :
    (steinerNetwork c I Acc π).Satisfies x α ↔
      (∀ o, c.eval I x o ∈ Acc o) ∧ α = fun e => c.program.trace I x e.1.wire := by
  refine ⟨fun hα => ?_, fun ⟨hx, htr⟩ => htr ▸ satisfies_steinerNetwork_trace (π := π) hx⟩
  have htr : α = fun e => c.program.trace I x e.1.wire := funext (steiner_eq_trace hα)
  refine ⟨fun o => ?_, htr⟩
  obtain ⟨-, -, ho⟩ := hα (.output o)
  dsimp only at ho
  subst htr
  rwa [wireValAt_trace] at ho

/-- `steinerNetwork` accepts an input iff every circuit output lies in `Acc o`. -/
theorem accepted_steinerNetwork :
    (steinerNetwork c I Acc π).accepted = {x | ∀ o, c.eval I x o ∈ Acc o} := by
  ext x
  exact ⟨fun ⟨_, hα⟩ => (satisfies_steinerNetwork_iff.mp hα).1,
    fun hx => ⟨_, satisfies_steinerNetwork_trace (π := π) hx⟩⟩

/-- Single-output specialization of `accepted_steinerNetwork`. -/
theorem accepted_steinerNetwork_single {c : Circuit σ n 1} {Acc : Set U}
    {π : Layout (Node c)} :
    (steinerNetwork c I (fun _ => Acc) π).accepted = {x | c.eval I x 0 ∈ Acc} := by
  rw [accepted_steinerNetwork]
  ext x
  exact ⟨fun h => h 0, fun h o => Subsingleton.elim o 0 ▸ h⟩

/-- Every input has at most one satisfying assignment in `steinerNetwork`. -/
theorem satisfies_steinerNetwork_unique {x : Fin n → U} {α β : SteinerEdge c → U}
    (hα : (steinerNetwork c I Acc π).Satisfies x α)
    (hβ : (steinerNetwork c I Acc π).Satisfies x β) : α = β :=
  (satisfies_steinerNetwork_iff.mp hα).2.trans (satisfies_steinerNetwork_iff.mp hβ).2.symm

end Network

end Steiner

end Cslib.Circuits.Frontier.Compiler
