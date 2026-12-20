/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.CriticalPath
public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Median
public import CslibFrontier.Computability.Circuit.Frontier.Network
public import CslibFrontier.Computability.Circuit.InnerSize
import Mathlib.Data.Finset.Sort

/-!
# Post-layout Steiner hypergraph compiler for bounded-fan-in circuits

In `CslibFrontier/Computability/Circuit/Frontier/Compiler/Network.lean`, each signal `w` of fan-out
`f_w` is expanded *before* choosing a vertex layout `π` into a fixed junction chain
`w --- j_0 --- j_1 --- ...` of `f_w` degree-`3` vertices. If `π` visits the consumers of `w` out of
chain order, the chain crosses a cut multiple times and pays multiple frontier bits for the single
value of `w`.

This module compiles a single-output circuit `c : Circuit σ n 1` directly to its **live multiary
signal hypergraph** and, *after* a layout `π : Layout (HyperNode c)` is chosen, routes each live
signal `w` along a `π`-monotone Steiner path (`hyperNetwork c I Acc π`) that crosses every frontier
at most once:

1. **Multiary root collapse (`rootSignal`, `evalFromRoots`).** Chains of nullary and unary gates
   cost zero vertices and zero frontier bits: every wire `w` evaluates as a pure function of at most
   one input or multiary gate (`arity ≥ 2`).
2. **Signal hypergraph (`HyperNode`, `LiveSignal`, `hyperEdge`, `hyperCut`, `hyperWidth`).** The
   vertices `HyperNode c = LiveGate c ⊕ Unit` are the live multiary gates (`≤ c.multiarySize`) plus
   one output vertex. Each live signal `w : LiveInput c ⊕ LiveGate c` spans the hyperedge
   `hyperEdge c w` of nodes producing or reading `w`. For fan-in at most `r`, every node belongs to
   at most `r + 1` hyperedges, every gate hyperedge has cardinality at least `2`, and
   `∑ w, |hyperEdge c w| ≤ (r + 1) |LiveGate c| + 1`.
3. **Post-layout Steiner network (`hyperNetwork`).** Given *any* layout `π : Layout (HyperNode c)`,
   sorting each `hyperEdge c w` in increasing `π`-order and linking consecutive vertices gives a
   constraint network of maximum degree at most `2 (r + 1)`, reading at most `max r 1` inputs per
   vertex, with **exact** frontier width `(hyperNetwork c I Acc π).width π = hyperWidth c π`,
   exact acceptance `{x | c.eval I x 0 ∈ Acc}`, and unique satisfying assignments.

## Main definitions

* `Cslib.Circuits.Frontier.Hypergraph.rootSignal`,
  `Cslib.Circuits.Frontier.Hypergraph.evalFromRoots`: tracing wires through unary/nullary chains to
  inputs and multiary gates.
* `Cslib.Circuits.Frontier.Hypergraph.LiveInput`, `Cslib.Circuits.Frontier.Hypergraph.LiveGate`,
  `Cslib.Circuits.Frontier.Hypergraph.LiveSignal`, `Cslib.Circuits.Frontier.Hypergraph.HyperNode`:
  live signals and hypergraph vertices of a circuit.
* `Cslib.Circuits.Frontier.Hypergraph.hyperEdge`, `Cslib.Circuits.Frontier.Hypergraph.hyperCut`,
  `Cslib.Circuits.Frontier.Hypergraph.hyperWidth`: signal hyperedges, hyperedge cuts, and hypergraph
  layout width.
* `Cslib.Circuits.Frontier.Hypergraph.SteinerEdge`,
  `Cslib.Circuits.Frontier.Hypergraph.hyperNetwork`: post-layout `π`-monotone Steiner constraint
  network.

## Main results

* `Cslib.Circuits.Frontier.Hypergraph.card_liveGate_le_multiarySize`,
  `Cslib.Circuits.Frontier.Hypergraph.card_hyperNode_le`: `|LiveGate c| ≤ c.multiarySize` and
  `|HyperNode c| ≤ c.multiarySize + 1`.
* `Cslib.Circuits.Frontier.Hypergraph.two_le_card_hyperEdge_gate`,
  `Cslib.Circuits.Frontier.Hypergraph.sum_card_hyperEdge_le_sum_arity`,
  `Cslib.Circuits.Frontier.Hypergraph.sum_card_hyperEdge_le`: structural hypergraph invariants
  (arity-sum pin bound and uniform bound under `c.FanInAtMost r`).
* `Cslib.Circuits.Frontier.Hypergraph.width_hyperNetwork`,
  `Cslib.Circuits.Frontier.Hypergraph.maxDegreeLE_hyperNetwork`,
  `Cslib.Circuits.Frontier.Hypergraph.ncard_readAt_hyperNetwork_le`,
  `Cslib.Circuits.Frontier.Hypergraph.accepted_hyperNetwork`,
  `Cslib.Circuits.Frontier.Hypergraph.satisfies_unique`: exactness, degree/read bounds, and exact
  width preservation of `hyperNetwork`.
-/

public section

namespace Cslib.Circuits.Frontier.Hypergraph

open Set Cslib.Circuits

variable {σ : Signature} {n : ℕ}

/-! ### Multiary root reduction through unary and nullary gates -/

/-- Follow unary chains back from any wire `w` to the unique input `.inl i` or multiary gate
`.inr k` (`arity ≥ 2`) on which `w` depends, or `none` if `w` reduces to a nullary constant. -/
def rootSignal (c : Circuit σ n 1) : Wire n c.size → Option (Fin n ⊕ Fin c.size)
  | .input i => some (.inl i)
  | .gate k =>
    if 2 ≤ σ.Arity (c.program.lines k).op then
      some (.inr k)
    else if h0 : 0 < σ.Arity (c.program.lines k).op then
      rootSignal c ((c.program.lines k).wires ⟨0, h0⟩)
    else
      none
termination_by w => w.rank
decreasing_by exact c.program.rank_lt_of_lines_eq k rfl ⟨0, h0⟩

private theorem rootSignal_inr_induction (c : Circuit σ n 1)
    {P : Wire n c.size → Fin c.size → Prop}
    (root : ∀ g, 2 ≤ σ.Arity (c.program.lines g).op → P (.gate g) g)
    (pass : ∀ g (h0 : 0 < σ.Arity (c.program.lines g).op) {k},
      P ((c.program.lines g).wires ⟨0, h0⟩) k → P (.gate g) k) :
    ∀ (w : Wire n c.size) {k : Fin c.size}, rootSignal c w = some (.inr k) → P w k := by
  refine c.program.wire_induction (fun i _ h => by simp [rootSignal] at h) fun g ih k h => ?_
  unfold rootSignal at h
  split_ifs at h with h2 h0
  · obtain rfl := Sum.inr.inj (Option.some.inj h)
    exact root g h2
  · exact pass g h0 (ih ⟨0, h0⟩ h)

/-- Every gate returned by `rootSignal` is a multiary gate (`arity ≥ 2`). -/
theorem rootSignal_mem_multiaryGates (c : Circuit σ n 1) :
    ∀ (w : Wire n c.size) {k : Fin c.size},
      rootSignal c w = some (.inr k) → k ∈ c.program.multiaryGates :=
  rootSignal_inr_induction c (fun _ h2 => Program.mem_multiaryGates.mpr h2) fun _ _ _ h => h

/-- If `rootSignal c w = some (.inr k)`, then `k + 1 ≤ w.rank`. -/
theorem rootSignal_gate_rank_le (c : Circuit σ n 1) :
    ∀ (w : Wire n c.size) {k : Fin c.size},
      rootSignal c w = some (.inr k) → (k : ℕ) + 1 ≤ w.rank :=
  rootSignal_inr_induction c (fun _ _ => le_rfl) fun g h0 _ h =>
    h.trans (c.program.rank_lt_of_lines_eq g rfl ⟨0, h0⟩).le

/-- Evaluate any wire `w` from a valuation `ρ` of inputs and multiary gates by evaluating only
the nullary and unary gates along the chain to `rootSignal c w`. -/
def evalFromRoots {U : Type*} (c : Circuit σ n 1) (I : Interpretation σ U)
    (ρ : Fin n ⊕ Fin c.size → U) : Wire n c.size → U
  | .input i => ρ (.inl i)
  | .gate k =>
    if 2 ≤ σ.Arity (c.program.lines k).op then
      ρ (.inr k)
    else
      I (c.program.lines k).op fun a =>
        evalFromRoots c I ρ ((c.program.lines k).wires a)
termination_by w => w.rank
decreasing_by exact c.program.rank_lt_of_lines_eq k rfl a

/-- `evalFromRoots c I ρ w` depends on `ρ` only at the single root `rootSignal c w` (if any). -/
theorem evalFromRoots_congr {U : Type*} (c : Circuit σ n 1) (I : Interpretation σ U)
    {ρ₁ ρ₂ : Fin n ⊕ Fin c.size → U} :
    ∀ (w : Wire n c.size),
      (∀ r, rootSignal c w = some r → ρ₁ r = ρ₂ r) →
        evalFromRoots c I ρ₁ w = evalFromRoots c I ρ₂ w := by
  refine c.program.wire_induction
    (fun i h => (evalFromRoots.eq_1 c I ρ₁ i).trans
      ((h (.inl i) (rootSignal.eq_1 c i)).trans (evalFromRoots.eq_1 c I ρ₂ i).symm))
    fun k ih h => ?_
  rw [evalFromRoots, evalFromRoots]
  split_ifs with h2
  · exact h (.inr k) (by simp [rootSignal, h2])
  · congr 1
    funext a
    have h0 : 0 < σ.Arity (c.program.lines k).op := Fin.pos a
    obtain rfl : a = ⟨0, h0⟩ := Fin.ext (by omega)
    exact ih ⟨0, h0⟩ fun r hr => h r (by simp [rootSignal, h2, h0, hr])

/-- Canonical root valuation induced by an input vector `x : Fin n → U`. -/
def trueRootVal {U : Type*} (c : Circuit σ n 1) (I : Interpretation σ U) (x : Fin n → U) :
    Fin n ⊕ Fin c.size → U
  | .inl i => x i
  | .inr k => c.program.trace I x (.gate k)

/-- Evaluating any wire from `trueRootVal c I x` recovers `c.program.trace I x`. -/
theorem evalFromRoots_trueRootVal {U : Type*} (c : Circuit σ n 1) (I : Interpretation σ U)
    (x : Fin n → U) :
    ∀ w : Wire n c.size, evalFromRoots c I (trueRootVal c I x) w = c.program.trace I x w := by
  refine c.program.wire_induction (fun i => evalFromRoots.eq_1 c I (trueRootVal c I x) i)
    fun k ih => ?_
  rw [evalFromRoots]
  split_ifs with h2
  · rfl
  · exact (c.program.trace_gate I x k).symm ▸ congrArg _ (funext ih)

/-! ### Live multiary gates, live signals, and signal hyperedges -/

/-- Reachability in the multiary root DAG from the designated output wire `c.outputs 0`. -/
inductive LiveRoot (c : Circuit σ n 1) : Fin n ⊕ Fin c.size → Prop
  /-- The root signal (if any) of the output wire is live. -/
  | output {r} : rootSignal c (c.outputs 0) = some r → LiveRoot c r
  /-- Every root signal read by an argument of a live gate is live. -/
  | arg {k : Fin c.size} : LiveRoot c (.inr k) →
      (a : Fin (σ.Arity (c.program.lines k).op)) →
      ∀ {r}, rootSignal c ((c.program.lines k).wires a) = some r → LiveRoot c r

theorem LiveRoot.mem_multiaryGates {c : Circuit σ n 1} {k : Fin c.size}
    (hk : LiveRoot c (.inr k)) : k ∈ c.program.multiaryGates := by
  cases hk with
  | output hr => exact rootSignal_mem_multiaryGates c (c.outputs 0) hr
  | arg _ a hr => exact rootSignal_mem_multiaryGates c ((c.program.lines _).wires a) hr

open Classical in
/-- Finset of input indices reachable in the multiary root DAG. -/
noncomputable def liveInputs (c : Circuit σ n 1) : Finset (Fin n) :=
  Finset.univ.filter fun i => LiveRoot c (.inl i)

open Classical in
/-- Finset of multiary gate indices reachable in the multiary root DAG. -/
noncomputable def liveGates (c : Circuit σ n 1) : Finset (Fin c.size) :=
  c.program.multiaryGates.filter fun k => LiveRoot c (.inr k)

/-- Type of live inputs of `c`. -/
abbrev LiveInput (c : Circuit σ n 1) : Type := ↥(liveInputs c)

/-- Type of live multiary gates of `c`. -/
abbrev LiveGate (c : Circuit σ n 1) : Type := ↥(liveGates c)

/-- Type of live signals of `c`: live inputs and live multiary gates. -/
abbrev LiveSignal (c : Circuit σ n 1) : Type := LiveInput c ⊕ LiveGate c

/-- Hypergraph vertices of `c`: one vertex per live multiary gate plus one output vertex. -/
abbrev HyperNode (c : Circuit σ n 1) : Type := LiveGate c ⊕ Unit

theorem mem_liveInputs_iff {c : Circuit σ n 1} {i : Fin n} :
    i ∈ liveInputs c ↔ LiveRoot c (.inl i) := by
  classical
  simp [liveInputs]

theorem mem_liveGates_iff {c : Circuit σ n 1} {k : Fin c.size} :
    k ∈ liveGates c ↔ LiveRoot c (.inr k) := by
  classical
  simp only [liveGates, Finset.mem_filter, and_iff_right_iff_imp]
  exact LiveRoot.mem_multiaryGates

/-- A circuit has at most `n` live inputs. -/
theorem card_liveInput_le (c : Circuit σ n 1) : Fintype.card (LiveInput c) ≤ n := by
  rw [Fintype.card_coe]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- A circuit has at most `c.multiarySize` live multiary gates. -/
theorem card_liveGate_le_multiarySize (c : Circuit σ n 1) :
    Fintype.card (LiveGate c) ≤ c.multiarySize := by
  classical
  rw [Fintype.card_coe, Circuit.multiarySize]
  exact Finset.card_filter_le _ _

/-- The number of hypergraph vertices is `|LiveGate c| + 1`. -/
theorem card_hyperNode_eq (c : Circuit σ n 1) :
    Fintype.card (HyperNode c) = Fintype.card (LiveGate c) + 1 := by
  rw [Fintype.card_sum, Fintype.card_unique (α := Unit)]

/-- The hypergraph has at most `c.multiarySize + 1` vertices. -/
theorem card_hyperNode_le (c : Circuit σ n 1) :
    Nat.card (HyperNode c) ≤ c.multiarySize + 1 := by
  rw [Nat.card_eq_fintype_card, card_hyperNode_eq]
  exact Nat.add_le_add_right (card_liveGate_le_multiarySize c) 1

/-- Underlying root index in `Fin n ⊕ Fin c.size` of a live signal. -/
def signalRoot {c : Circuit σ n 1} : LiveSignal c → Fin n ⊕ Fin c.size
  | .inl i => .inl i.val
  | .inr g => .inr g.val

theorem signalRoot_injective {c : Circuit σ n 1} :
    Function.Injective (signalRoot (c := c)) := by
  rintro (i₁ | g₁) (i₂ | g₂) h <;>
    simp only [signalRoot, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  · exact congrArg Sum.inl (Subtype.ext h)
  · exact congrArg Sum.inr (Subtype.ext h)

theorem signalRoot_live {c : Circuit σ n 1} (w : LiveSignal c) : LiveRoot c (signalRoot w) := by
  rcases w with i | g
  · exact (mem_liveInputs_iff.mp i.property)
  · exact (mem_liveGates_iff.mp g.property)

/-- Lift a root `r` known to satisfy `LiveRoot c r` into `LiveSignal c`. -/
noncomputable def liftLiveSignal {c : Circuit σ n 1} (r : Fin n ⊕ Fin c.size)
    (hr : LiveRoot c r) : LiveSignal c :=
  match r with
  | .inl i => .inl ⟨i, mem_liveInputs_iff.mpr hr⟩
  | .inr k => .inr ⟨k, mem_liveGates_iff.mpr hr⟩

@[simp] theorem signalRoot_liftLiveSignal {c : Circuit σ n 1} (r : Fin n ⊕ Fin c.size)
    (hr : LiveRoot c r) : signalRoot (liftLiveSignal r hr) = r := by
  cases r <;> rfl

/-- Incidence predicate between a live signal `w` and a hypergraph vertex `u`: `u` belongs to `w`'s
hyperedge when `u` produces `w` (`w = .inr g` at `u = .inl g`) or reads `w`. -/
def NodeInEdge (c : Circuit σ n 1) (w : LiveSignal c) : HyperNode c → Prop
  | .inl g =>
    w = .inr g ∨
      ∃ a : Fin (σ.Arity (c.program.lines g.val).op),
        rootSignal c ((c.program.lines g.val).wires a) = some (signalRoot w)
  | .inr () =>
    rootSignal c (c.outputs 0) = some (signalRoot w)

open Classical in
/-- Hyperedge of a live signal `w`: all hypergraph nodes producing or consuming `w`. -/
noncomputable def hyperEdge (c : Circuit σ n 1) (w : LiveSignal c) : Finset (HyperNode c) :=
  Finset.univ.filter (NodeInEdge c w)

theorem mem_hyperEdge_iff {c : Circuit σ n 1} {w : LiveSignal c} {u : HyperNode c} :
    u ∈ hyperEdge c w ↔ NodeInEdge c w u := by
  classical
  simp [hyperEdge]

theorem self_mem_hyperEdge {c : Circuit σ n 1} (g : LiveGate c) :
    (.inl g : HyperNode c) ∈ hyperEdge c (.inr g) :=
  mem_hyperEdge_iff.mpr (Or.inl rfl)

/-- Every live signal belongs to at least one consumer node, so its hyperedge is nonempty. -/
theorem hyperEdge_nonempty (c : Circuit σ n 1) (w : LiveSignal c) :
    (hyperEdge c w).Nonempty := by
  rcases w with ⟨i, hi⟩ | g
  · cases mem_liveInputs_iff.mp hi with
    | output hout => exact ⟨.inr (), mem_hyperEdge_iff.mpr hout⟩
    | @arg k hk a _ harg =>
      exact ⟨.inl ⟨k, mem_liveGates_iff.mpr hk⟩, mem_hyperEdge_iff.mpr (Or.inr ⟨a, harg⟩)⟩
  · exact ⟨.inl g, self_mem_hyperEdge g⟩

theorem card_hyperEdge_pos (c : Circuit σ n 1) (w : LiveSignal c) :
    1 ≤ (hyperEdge c w).card :=
  Finset.card_pos.mpr (hyperEdge_nonempty c w)

/-- Every live multiary gate has hyperedge cardinality at least `2`: its own vertex `.inl g` plus
at least one consumer vertex strictly later in topological order (or the output vertex). -/
theorem two_le_card_hyperEdge_gate (c : Circuit σ n 1) (g : LiveGate c) :
    2 ≤ (hyperEdge c (.inr g)).card := by
  refine Finset.one_lt_card_iff.mpr ?_
  cases mem_liveGates_iff.mp g.property with
  | output hout =>
    exact ⟨.inl g, .inr (), self_mem_hyperEdge g, mem_hyperEdge_iff.mpr hout, by simp⟩
  | @arg k hk a _ harg =>
    refine ⟨.inl g, .inl ⟨k, mem_liveGates_iff.mpr hk⟩, self_mem_hyperEdge g,
      mem_hyperEdge_iff.mpr (Or.inr ⟨a, harg⟩), fun h => ?_⟩
    have hlt := (rootSignal_gate_rank_le c _ harg).trans_lt (c.program.rank_lt_of_lines_eq k rfl a)
    have heq : (g.val : ℕ) = k := congrArg (fun x : LiveGate c => (x.val : ℕ)) (Sum.inl.inj h)
    simp only [Wire.rank_gate] at hlt
    omega

/-- At the output node `.inr ()`, at most `1` live signal is incident. -/
theorem card_signals_at_output_le (c : Circuit σ n 1) :
    (Finset.univ.filter fun w : LiveSignal c => (.inr () : HyperNode c) ∈ hyperEdge c w).card ≤
      1 := by
  refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_hyperEdge_iff, NodeInEdge] at hw₁ hw₂
  exact signalRoot_injective (Option.some.inj (hw₁.symm.trans hw₂))

private theorem card_arg_signals_at_gate_le_arity {c : Circuit σ n 1}
    (g : LiveGate c) :
    (Finset.univ.filter fun w : LiveSignal c =>
      ∃ a : Fin (σ.Arity (c.program.lines g.val).op),
        rootSignal c ((c.program.lines g.val).wires a) = some (signalRoot w)).card ≤
      σ.Arity (c.program.lines g.val).op := by
  classical
  have hsub : (Finset.univ.filter fun w : LiveSignal c =>
      ∃ a : Fin (σ.Arity (c.program.lines g.val).op),
        rootSignal c ((c.program.lines g.val).wires a) = some (signalRoot w)).image
        (some ∘ signalRoot) ⊆
      Finset.univ.image fun a => rootSignal c ((c.program.lines g.val).wires a) := by
    intro r hr
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hw).2
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩
  rw [← Finset.card_image_of_injective _ ((Option.some_injective _).comp signalRoot_injective)]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (by simp))

private theorem card_signals_at_gate_le_arity {c : Circuit σ n 1}
    (g : LiveGate c) :
    (Finset.univ.filter fun w : LiveSignal c => (.inl g : HyperNode c) ∈ hyperEdge c w).card ≤
      σ.Arity (c.program.lines g.val).op + 1 := by
  classical
  refine (Finset.card_le_card (t := insert (.inr g) (Finset.univ.filter fun w : LiveSignal c =>
      ∃ a : Fin (σ.Arity (c.program.lines g.val).op),
        rootSignal c ((c.program.lines g.val).wires a) = some (signalRoot w))) ?_).trans
    ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (card_arg_signals_at_gate_le_arity g) 1))
  intro w hw
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_hyperEdge_iff, NodeInEdge] at hw
  rcases hw with rfl | ha
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ w, ha⟩)

/-- At a live gate `.inl g` in a circuit with `c.FanInAtMost r`, at most `r` argument signals
(other than `.inr g` itself) and at most `r + 1` total live signals are incident. -/
theorem card_arg_signals_at_gate_le {c : Circuit σ n 1} {r : ℕ} (hfan : c.FanInAtMost r)
    (g : LiveGate c) :
    (Finset.univ.filter fun w : LiveSignal c =>
      ∃ a : Fin (σ.Arity (c.program.lines g.val).op),
        rootSignal c ((c.program.lines g.val).wires a) = some (signalRoot w)).card ≤ r :=
  (card_arg_signals_at_gate_le_arity g).trans (Program.fanInAtMost_iff.mp hfan g.val)

theorem card_signals_at_gate_le {c : Circuit σ n 1} {r : ℕ} (hfan : c.FanInAtMost r)
    (g : LiveGate c) :
    (Finset.univ.filter fun w : LiveSignal c => (.inl g : HyperNode c) ∈ hyperEdge c w).card ≤
      r + 1 :=
  (card_signals_at_gate_le_arity g).trans
    (Nat.add_le_add_right (Program.fanInAtMost_iff.mp hfan g.val) 1)

theorem card_signals_at_node_le {c : Circuit σ n 1} {r : ℕ} (hfan : c.FanInAtMost r)
    (u : HyperNode c) :
    (Finset.univ.filter fun w : LiveSignal c => u ∈ hyperEdge c w).card ≤ r + 1 := by
  rcases u with g | ⟨⟩
  · exact card_signals_at_gate_le hfan g
  · exact (card_signals_at_output_le c).trans (Nat.le_add_left 1 r)

/-- Total pin count (sum of hyperedge sizes) across all live signals is at most
`∑ g : LiveGate c, (arity g + 1) + 1`: each live gate supplies one producer pin and at most its
own arity in distinct argument signals, and the output vertex supplies at most one pin. -/
theorem sum_card_hyperEdge_le_sum_arity (c : Circuit σ n 1) :
    ∑ w : LiveSignal c, (hyperEdge c w).card ≤
      (∑ g : LiveGate c, (σ.Arity (c.program.lines g.val).op + 1)) + 1 := by
  classical
  have hswap : ∑ w : LiveSignal c, (hyperEdge c w).card =
      ∑ u : HyperNode c, (Finset.univ.filter fun w : LiveSignal c => u ∈ hyperEdge c w).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hswap, Fintype.sum_sum_type, Finset.univ_unique (α := Unit), PUnit.default_eq_unit,
    Finset.sum_singleton]
  exact Nat.add_le_add (Finset.sum_le_sum fun g _ => card_signals_at_gate_le_arity g)
    (card_signals_at_output_le c)

/-- Total pin count (sum of hyperedge sizes) across all live signals is at most
`(r + 1) |LiveGate c| + 1`. -/
theorem sum_card_hyperEdge_le {c : Circuit σ n 1} {r : ℕ} (hfan : c.FanInAtMost r) :
    ∑ w : LiveSignal c, (hyperEdge c w).card ≤ (r + 1) * Fintype.card (LiveGate c) + 1 := by
  refine (sum_card_hyperEdge_le_sum_arity c).trans (Nat.add_le_add_right ?_ 1)
  calc _ ≤ ∑ _g : LiveGate c, (r + 1) :=
        Finset.sum_le_sum fun g _ => Nat.add_le_add_right (Program.fanInAtMost_iff.mp hfan g.val) 1
    _ = (r + 1) * Fintype.card (LiveGate c) := by simp [Nat.mul_comm]

/-! ### Signal cuts and hypergraph layout width -/

/-- A hyperedge `e : Finset V` straddles `L : Set V` when it meets both `L` and `Lᶜ`. -/
@[expose] def HyperedgeStraddles {V : Type*} (e : Finset V) (L : Set V) : Prop :=
  (∃ u ∈ e, u ∈ L) ∧ (∃ v ∈ e, v ∉ L)

/-- Along a real vertex-score threshold `{u | f u < t}`, `HyperedgeStraddles e {u | f u < t}` is
definitionally equivalent to `StraddlesOn f t ↑e`. -/
theorem hyperedgeStraddles_threshold_iff {V : Type*} (e : Finset V) (f : V → ℝ) (t : ℝ) :
    HyperedgeStraddles e {u | f u < t} ↔ StraddlesOn f t (e : Set V) := by
  simp [HyperedgeStraddles, StraddlesOn]

open Classical in
/-- Signal frontier of `L`: the live signals whose hyperedge straddles `L`. -/
noncomputable def hyperCut (c : Circuit σ n 1) (L : Set (HyperNode c)) : Finset (LiveSignal c) :=
  Finset.univ.filter fun w => HyperedgeStraddles (hyperEdge c w) L

@[simp] theorem mem_hyperCut_iff {c : Circuit σ n 1} {L : Set (HyperNode c)} {w : LiveSignal c} :
    w ∈ hyperCut c L ↔ HyperedgeStraddles (hyperEdge c w) L := by
  classical
  simp [hyperCut]

/-- Hypergraph cutwidth of layout `π : Layout (HyperNode c)`: maximum size of `hyperCut` across all
prefixes `π.initial t`. -/
@[expose] noncomputable def hyperWidth (c : Circuit σ n 1) (π : Layout (HyperNode c)) : ℕ :=
  (Finset.range (Nat.card (HyperNode c))).sup fun t => (hyperCut c (π.initial t)).card

/-! ### Post-layout `π`-monotone Steiner constraint network -/

/-- Edges of the post-layout Steiner chain network: `|hyperEdge c w| - 1` chain edges for each live
signal `w : LiveSignal c`. -/
abbrev SteinerEdge (c : Circuit σ n 1) : Type :=
  Σ w : LiveSignal c, Fin ((hyperEdge c w).card - 1)

/-- Canonical `π`-increasing enumeration of `hyperEdge c w`. -/
noncomputable def steinerNode {c : Circuit σ n 1} (π : Layout (HyperNode c)) (w : LiveSignal c) :
    Fin (hyperEdge c w).card → HyperNode c :=
  let sFin : Finset (Fin (Nat.card (HyperNode c))) := (hyperEdge c w).map π.toEmbedding
  have hcard : sFin.card = (hyperEdge c w).card := Finset.card_map _
  fun j => π.symm (sFin.orderEmbOfFin hcard j)

private theorem pi_steinerNode_strictMono {c : Circuit σ n 1} (π : Layout (HyperNode c))
    (w : LiveSignal c) :
    StrictMono fun j : Fin (hyperEdge c w).card => π (steinerNode π w j) := by
  intro j₁ j₂ hj
  simp only [steinerNode, Equiv.apply_symm_apply]
  exact ((hyperEdge c w).map π.toEmbedding |>.orderEmbOfFin (Finset.card_map _)).strictMono hj

private theorem steinerNode_injective {c : Circuit σ n 1} (π : Layout (HyperNode c))
    (w : LiveSignal c) : Function.Injective (steinerNode π w) :=
  fun _ _ h => (pi_steinerNode_strictMono π w).injective (congrArg π h)

private theorem steinerNode_mem {c : Circuit σ n 1} (π : Layout (HyperNode c)) (w : LiveSignal c)
    (j : Fin (hyperEdge c w).card) : steinerNode π w j ∈ hyperEdge c w := by
  obtain ⟨u, hu, heq⟩ := Finset.mem_map.mp
    (Finset.orderEmbOfFin_mem ((hyperEdge c w).map π.toEmbedding) (Finset.card_map _) j)
  simpa only [steinerNode, ← heq, Equiv.coe_toEmbedding, π.symm_apply_apply] using hu

private theorem exists_steinerNode_eq {c : Circuit σ n 1} (π : Layout (HyperNode c))
    {w : LiveSignal c} {u : HyperNode c} (hu : u ∈ hyperEdge c w) :
    ∃ j : Fin (hyperEdge c w).card, steinerNode π w j = u := by
  have hmem :
      π u ∈ range (((hyperEdge c w).map π.toEmbedding).orderEmbOfFin (Finset.card_map _)) := by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_map_of_mem _ hu
  obtain ⟨j, hj⟩ := hmem
  exact ⟨j, by simp [steinerNode, hj]⟩

/-- Underlying multigraph of `π`-monotone Steiner chains on `HyperNode c`. -/
noncomputable def steinerGraph (c : Circuit σ n 1) (π : Layout (HyperNode c)) :
    Multigraph (HyperNode c) (SteinerEdge c) where
  src e := steinerNode π e.1 ⟨e.2.val, by omega⟩
  tgt e := steinerNode π e.1 ⟨e.2.val + 1, by omega⟩

private theorem steinerGraph_end_mem {c : Circuit σ n 1} {π : Layout (HyperNode c)}
    {e : SteinerEdge c} {u : HyperNode c}
    (hu : (steinerGraph c π).src e = u ∨ (steinerGraph c π).tgt e = u) :
    u ∈ hyperEdge c e.1 := by
  rcases hu with rfl | rfl <;> exact steinerNode_mem π e.1 _

theorem loopless_steinerGraph (c : Circuit σ n 1) (π : Layout (HyperNode c)) :
    (steinerGraph c π).Loopless := by
  intro e h
  have hlt : π ((steinerGraph c π).src e) < π ((steinerGraph c π).tgt e) :=
    pi_steinerNode_strictMono π e.1 (by simp [Fin.lt_def])
  exact hlt.ne (congrArg π h)

/-- Canonical consumer vertex at which live input `i` is read in `hyperNetwork`. -/
noncomputable def inputAnchor (c : Circuit σ n 1) (i : LiveInput c) : HyperNode c :=
  (hyperEdge_nonempty c (.inl i)).choose

theorem inputAnchor_mem (c : Circuit σ n 1) (i : LiveInput c) :
    inputAnchor c i ∈ hyperEdge c (.inl i) :=
  (hyperEdge_nonempty c (.inl i)).choose_spec

theorem inputAnchor_ne_self_signal {c : Circuit σ n 1} (i : LiveInput c) (g : LiveGate c)
    (h : inputAnchor c i = .inl g) :
    ∃ a : Fin (σ.Arity (c.program.lines g.val).op),
      rootSignal c ((c.program.lines g.val).wires a) = some (.inl i.val) := by
  have hmem := h ▸ inputAnchor_mem c i
  rcases mem_hyperEdge_iff.mp hmem with h_eq | ha
  · nomatch h_eq
  · exact ha

open Classical in
/-- Extend a local signal valuation at `u` to all of `Fin n ⊕ Fin c.size` using fallback `u₀`. -/
noncomputable def extendLocalVal {U : Type*} {c : Circuit σ n 1} (u : HyperNode c) (u₀ : U)
    (val : {w : LiveSignal c // u ∈ hyperEdge c w} → U) : Fin n ⊕ Fin c.size → U
  | .inl i =>
    if hi : i ∈ liveInputs c then
      if hu : u ∈ hyperEdge c (.inl ⟨i, hi⟩) then val ⟨.inl ⟨i, hi⟩, hu⟩ else u₀
    else u₀
  | .inr k =>
    if hk : k ∈ liveGates c then
      if hu : u ∈ hyperEdge c (.inr ⟨k, hk⟩) then val ⟨.inr ⟨k, hk⟩, hu⟩ else u₀
    else u₀

private theorem extendLocalVal_eq {U : Type*} {c : Circuit σ n 1} (u : HyperNode c) (u₀ : U)
    (val : {w : LiveSignal c // u ∈ hyperEdge c w} → U) (w : LiveSignal c)
    (hu : u ∈ hyperEdge c w) :
    extendLocalVal u u₀ val (signalRoot w) = val ⟨w, hu⟩ := by
  rcases w with ⟨i, hi⟩ | ⟨g, hg⟩
  · simp [signalRoot, extendLocalVal, hi, hu]
  · simp [signalRoot, extendLocalVal, hg, hu]

/-- Every root read by an argument of a live gate `g` is the root of a live signal whose hyperedge
contains `.inl g`. -/
private theorem exists_signal_of_arg {c : Circuit σ n 1} (g : LiveGate c)
    {a : Fin (σ.Arity (c.program.lines g.val).op)} {r : Fin n ⊕ Fin c.size}
    (hr : rootSignal c ((c.program.lines g.val).wires a) = some r) :
    ∃ w : LiveSignal c, (.inl g : HyperNode c) ∈ hyperEdge c w ∧ signalRoot w = r :=
  ⟨liftLiveSignal r (.arg (mem_liveGates_iff.mp g.property) a hr),
    mem_hyperEdge_iff.mpr (Or.inr ⟨a, signalRoot_liftLiveSignal _ _ ▸ hr⟩),
    signalRoot_liftLiveSignal _ _⟩

/-- The root of the output wire is the root of a live signal whose hyperedge contains the output
vertex. -/
private theorem exists_signal_of_output {c : Circuit σ n 1} {r : Fin n ⊕ Fin c.size}
    (hr : rootSignal c (c.outputs 0) = some r) :
    ∃ w : LiveSignal c, (.inr () : HyperNode c) ∈ hyperEdge c w ∧ signalRoot w = r :=
  ⟨liftLiveSignal r (.output hr), mem_hyperEdge_iff.mpr (by simp [NodeInEdge, hr]),
    signalRoot_liftLiveSignal _ _⟩

open Classical in
/-- Post-layout Steiner constraint network for `c : Circuit σ n 1` along layout `π`. -/
noncomputable def hyperNetwork {U : Type*} (c : Circuit σ n 1) (I : Interpretation σ U)
    (Acc : Set U) (π : Layout (HyperNode c)) :
    Network U (Fin n) (HyperNode c) (SteinerEdge c) where
  toMultigraph := steinerGraph c π
  site i := if hi : i ∈ liveInputs c then some (inputAnchor c ⟨i, hi⟩) else none
  Constraint u x α :=
    ∃ val : {w : LiveSignal c // u ∈ hyperEdge c w} → U,
      (∀ (e : SteinerEdge c) (he : (steinerGraph c π).src e = u ∨ (steinerGraph c π).tgt e = u),
        α e = val ⟨e.1, steinerGraph_end_mem he⟩) ∧
      (∀ (i : LiveInput c) (ha : inputAnchor c i = u),
        val ⟨.inl i, ha ▸ inputAnchor_mem c i⟩ = x i.val) ∧
      match u with
      | .inl g =>
        val ⟨.inr g, self_mem_hyperEdge g⟩ =
          I (c.program.lines g.val).op fun a =>
            evalFromRoots c I (extendLocalVal (.inl g) (c.eval I x 0) val)
              ((c.program.lines g.val).wires a)
      | .inr () =>
        evalFromRoots c I (extendLocalVal (.inr ()) (c.eval I x 0) val) (c.outputs 0) ∈ Acc
  constraint_congr u x x' α α' hx hα := by
    rintro ⟨val, hedge, hinp, hsem⟩
    refine ⟨val, fun e he => (hα e he).symm.trans (hedge e he), fun i ha => ?_, ?_⟩
    · rw [hinp i ha]
      exact hx i.val (by simp [i.property, ha])
    · rcases u with g | ⟨⟩
      · dsimp only at hsem ⊢
        rw [hsem]
        congr 1
        funext a
        refine evalFromRoots_congr c I ((c.program.lines g.val).wires a) fun r hr => ?_
        obtain ⟨w, hw, rfl⟩ := exists_signal_of_arg g hr
        simp only [extendLocalVal_eq _ _ _ w hw]
      · dsimp only at hsem ⊢
        have heq : evalFromRoots c I (extendLocalVal (.inr ()) (c.eval I x 0) val) (c.outputs 0) =
            evalFromRoots c I (extendLocalVal (.inr ()) (c.eval I x' 0) val) (c.outputs 0) := by
          refine evalFromRoots_congr c I (c.outputs 0) fun r hr => ?_
          obtain ⟨w, hw, rfl⟩ := exists_signal_of_output hr
          simp only [extendLocalVal_eq _ _ _ w hw]
        rwa [← heq]

/-! ### Exact width, degree, read-count, and semantic exactness of `hyperNetwork` -/

/-- Along layout `π`, a signal `w`'s Steiner chain crosses `π.initial t` at most once, and crosses
if and only if `hyperEdge c w` straddles `π.initial t`. -/
theorem ncard_frontier_hyperNetwork {U : Type*} (c : Circuit σ n 1) (I : Interpretation σ U)
    (Acc : Set U) (π : Layout (HyperNode c)) (t : ℕ) :
    ((hyperNetwork c I Acc π).frontier π t).ncard = (hyperCut c (π.initial t)).card := by
  classical
  set F := (hyperNetwork c I Acc π).frontier π t
  have hmem_F (e : SteinerEdge c) :
      e ∈ F ↔ (π (steinerNode π e.1 ⟨e.2.val, by omega⟩) : ℕ) < t ∧
        t ≤ (π (steinerNode π e.1 ⟨e.2.val + 1, by omega⟩) : ℕ) := by
    have hlt : (π (steinerNode π e.1 ⟨e.2.val, by omega⟩) : ℕ) <
        (π (steinerNode π e.1 ⟨e.2.val + 1, by omega⟩) : ℕ) :=
      pi_steinerNode_strictMono π e.1 (by simp [Fin.lt_def])
    simp only [F, Multigraph.mem_frontier, hyperNetwork, steinerGraph]
    omega
  have hinj : InjOn (fun e : SteinerEdge c => e.1) F := by
    rintro ⟨w, j₁⟩ h₁ ⟨_, j₂⟩ h₂ rfl
    rw [hmem_F] at h₁ h₂
    dsimp only at h₁ h₂
    suffices hjeq : (j₁ : ℕ) = (j₂ : ℕ) from congrArg (Sigma.mk w) (Fin.ext hjeq)
    have hmono {a b : Fin ((hyperEdge c w).card - 1)} (hab : a.val < b.val) :
        (π (steinerNode π w ⟨a.val + 1, by omega⟩) : ℕ) ≤ π (steinerNode π w ⟨b.val, by omega⟩) :=
      Fin.le_iff_val_le_val.mp <|
        (pi_steinerNode_strictMono π w).monotone (by simp [Fin.le_def]; omega)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt <;> have := hmono hlt <;> omega
  have himg : (fun e : SteinerEdge c => e.1) '' F =
      (hyperCut c (π.initial t) : Set (LiveSignal c)) := by
    ext w
    simp only [Set.mem_image, Finset.mem_coe, hyperCut, Finset.mem_filter, Finset.mem_univ,
      true_and, HyperedgeStraddles, Layout.mem_initial, not_lt]
    constructor
    · rintro ⟨⟨w', j⟩, heF, rfl⟩
      rw [hmem_F] at heF
      exact ⟨⟨_, steinerNode_mem π w' ⟨j.val, by omega⟩, heF.1⟩,
        ⟨_, steinerNode_mem π w' ⟨j.val + 1, by omega⟩, heF.2⟩⟩
    · rintro ⟨⟨u, hu, hpu⟩, ⟨v, hv, hpv⟩⟩
      obtain ⟨ju, rfl⟩ := exists_steinerNode_eq π hu
      obtain ⟨jv, rfl⟩ := exists_steinerNode_eq π hv
      let S : Finset (Fin (hyperEdge c w).card) :=
        Finset.univ.filter fun j => (π (steinerNode π w j) : ℕ) < t
      have hSne : S.Nonempty := ⟨ju, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpu⟩⟩
      set j := S.max' hSne
      have hj_lt : (π (steinerNode π w j) : ℕ) < t := (Finset.mem_filter.mp (S.max'_mem hSne)).2
      have hjv : j < jv :=
        (pi_steinerNode_strictMono π w).lt_iff_lt.mp (Fin.lt_def.mpr (hj_lt.trans_le hpv))
      have hj1 : j.val + 1 < (hyperEdge c w).card :=
        Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hjv) jv.isLt
      have hj1_ge : t ≤ (π (steinerNode π w ⟨j.val + 1, hj1⟩) : ℕ) := by
        by_contra! hlt'
        exact (Fin.le_iff_val_le_val.mp (S.le_max' ⟨j.val + 1, hj1⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩))).not_gt (Nat.lt_succ_self j.val)
      exact ⟨⟨w, ⟨j.val, by omega⟩⟩, (hmem_F ⟨w, ⟨j.val, by omega⟩⟩).mpr ⟨hj_lt, hj1_ge⟩, rfl⟩
  rw [← hinj.ncard_image, himg, ncard_coe_finset]

/-- **Exact width preservation:** the Steiner network width along `π` equals `hyperWidth c π`. -/
theorem width_hyperNetwork {U : Type*} (c : Circuit σ n 1) (I : Interpretation σ U)
    (Acc : Set U) (π : Layout (HyperNode c)) :
    (hyperNetwork c I Acc π).width π = hyperWidth c π := by
  simp only [Multigraph.width, hyperWidth]
  exact Finset.sup_congr rfl fun t _ => ncard_frontier_hyperNetwork c I Acc π t

/-- In a circuit of fan-in at most `r`, `hyperNetwork c I Acc π` has maximum degree at most
`2 * (r + 1)` (at most `2` chain edges at `u` for each of the `≤ r + 1` signals containing `u`). -/
theorem maxDegreeLE_hyperNetwork {U : Type*} {c : Circuit σ n 1} {r : ℕ} (hfan : c.FanInAtMost r)
    (I : Interpretation σ U) (Acc : Set U) (π : Layout (HyperNode c)) :
    (hyperNetwork c I Acc π).MaxDegreeLE (2 * (r + 1)) := by
  classical
  intro u
  let S : Finset (LiveSignal c) := Finset.univ.filter fun w => u ∈ hyperEdge c w
  let tag : {e : SteinerEdge c // e ∈ (hyperNetwork c I Acc π).incidenceSet u} → S × Bool :=
    fun ⟨e, he⟩ =>
      ⟨⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, steinerGraph_end_mem he⟩⟩,
        decide ((steinerGraph c π).src e = u)⟩
  have htag_inj : Function.Injective tag := by
    rintro ⟨⟨w₁, j₁⟩, he₁⟩ ⟨⟨w₂, j₂⟩, he₂⟩ h
    obtain ⟨hw, hb⟩ := Prod.mk.inj h
    obtain rfl : w₁ = w₂ := congrArg Subtype.val hw
    by_cases hs₁ : (steinerGraph c π).src ⟨w₁, j₁⟩ = u
    · have hs₂ : (steinerGraph c π).src ⟨w₁, j₂⟩ = u := by simpa [tag, hs₁] using hb
      exact Subtype.ext (congrArg (Sigma.mk w₁)
        (Fin.ext (Fin.mk.inj (steinerNode_injective π w₁ (hs₁.trans hs₂.symm)))))
    · have ht₂ : (steinerGraph c π).tgt ⟨w₁, j₂⟩ = u :=
        he₂.resolve_left (by simpa [tag, hs₁, hyperNetwork] using hb)
      have ht₁ : (steinerGraph c π).tgt ⟨w₁, j₁⟩ = u := he₁.resolve_left hs₁
      exact Subtype.ext (congrArg (Sigma.mk w₁) (Fin.ext
        (Nat.succ_injective (Fin.mk.inj (steinerNode_injective π w₁ (ht₁.trans ht₂.symm))))))
  rw [← Nat.card_coe_set_eq]
  refine (Nat.card_le_card_of_injective tag htag_inj).trans ?_
  simpa [Nat.card_prod, Nat.card_eq_fintype_card, mul_comm] using
    Nat.mul_le_mul_left 2 (card_signals_at_node_le hfan u)

/-- Every vertex of `hyperNetwork c I Acc π` reads at most `max r 1` inputs. -/
theorem ncard_readAt_hyperNetwork_le {U : Type*} {c : Circuit σ n 1} {r : ℕ}
    (hfan : c.FanInAtMost r) (I : Interpretation σ U) (Acc : Set U) (π : Layout (HyperNode c))
    (u : HyperNode c) :
    ((hyperNetwork c I Acc π).readAt u).ncard ≤ max r 1 := by
  classical
  rcases u with g | ⟨⟩
  · have hsub : (fun i : Fin n => some (.inl i : Fin n ⊕ Fin c.size)) ''
        (hyperNetwork c I Acc π).readAt (.inl g) ⊆
        range fun a => rootSignal c ((c.program.lines g.val).wires a) := by
      rintro _ ⟨i, hi, rfl⟩
      simp only [Network.readAt, hyperNetwork, mem_ofPred_eq] at hi
      split_ifs at hi with hm
      rcases mem_hyperEdge_iff.mp (Option.some.inj hi ▸ inputAnchor_mem c ⟨i, hm⟩) with h | ⟨a, ha⟩
      · nomatch h
      · exact ⟨a, ha⟩
    rw [← ncard_image_of_injective _ ((Option.some_injective _).comp Sum.inl_injective)]
    refine ((ncard_le_ncard hsub (toFinite _)).trans ?_).trans
      ((Program.fanInAtMost_iff.mp hfan g.val).trans (le_max_left r 1))
    rw [← image_univ]
    exact (ncard_image_le (toFinite _)).trans_eq (by simp)
  · refine ((ncard_le_one (toFinite _)).mpr fun i₁ h₁ i₂ h₂ => ?_).trans (le_max_right r 1)
    simp only [Network.readAt, hyperNetwork, mem_ofPred_eq] at h₁ h₂
    split_ifs at h₁ with hm₁
    split_ifs at h₂ with hm₂
    have he₁ := mem_hyperEdge_iff.mp (Option.some.inj h₁ ▸ inputAnchor_mem c ⟨i₁, hm₁⟩)
    have he₂ := mem_hyperEdge_iff.mp (Option.some.inj h₂ ▸ inputAnchor_mem c ⟨i₂, hm₂⟩)
    simp only [NodeInEdge, signalRoot] at he₁ he₂
    exact Sum.inl.inj (Option.some.inj (he₁.symm.trans he₂))

/-- The inputs read by `hyperNetwork c I Acc π` are precisely `liveInputs c`. -/
theorem read_hyperNetwork {U : Type*} (c : Circuit σ n 1) (I : Interpretation σ U)
    (Acc : Set U) (π : Layout (HyperNode c)) :
    (hyperNetwork c I Acc π).read = (liveInputs c : Set (Fin n)) := by
  ext i
  simp only [Network.read, Network.readIn, mem_univ, true_and, hyperNetwork, mem_ofPred_eq,
    Finset.mem_coe]
  by_cases hi : i ∈ liveInputs c <;> simp [hi]

/-- Canonical edge valuation carrying the true trace value of every live signal. -/
def traceSteinerVal {U : Type*} (c : Circuit σ n 1) (I : Interpretation σ U) (x : Fin n → U)
    (e : SteinerEdge c) : U :=
  trueRootVal c I x (signalRoot e.1)

/-- `traceSteinerVal c I x` satisfies `hyperNetwork c I Acc π` iff `c.eval I x 0 ∈ Acc`, and is the
*unique* satisfying edge valuation for `x`. -/
theorem satisfies_iff_eq_traceSteinerVal {U : Type*} (c : Circuit σ n 1) (I : Interpretation σ U)
    (Acc : Set U) (π : Layout (HyperNode c)) (x : Fin n → U) (α : SteinerEdge c → U) :
    (hyperNetwork c I Acc π).Satisfies x α ↔
      α = traceSteinerVal c I x ∧ c.eval I x 0 ∈ Acc := by
  have heval {u : HyperNode c} {v : {w : LiveSignal c // u ∈ hyperEdge c w} → U}
      {wire : Wire n c.size}
      (h : ∀ r, rootSignal c wire = some r →
        ∃ w, ∃ hw : u ∈ hyperEdge c w, signalRoot w = r ∧ v ⟨w, hw⟩ = trueRootVal c I x r) :
      evalFromRoots c I (extendLocalVal u (c.eval I x 0) v) wire = c.program.trace I x wire := by
    rw [← evalFromRoots_trueRootVal c I x wire]
    refine evalFromRoots_congr c I wire fun r hr => ?_
    obtain ⟨w, hw, rfl, hvw⟩ := h r hr
    rw [extendLocalVal_eq u _ v w hw, hvw]
  constructor
  · intro hsat
    choose val hedge hinp hsem using hsat
    have hconst (w : LiveSignal c) :
        ∀ (m : ℕ) (hm : m < (hyperEdge c w).card),
          val (steinerNode π w ⟨m, hm⟩) ⟨w, steinerNode_mem π w ⟨m, hm⟩⟩ =
            val (steinerNode π w ⟨0, card_hyperEdge_pos c w⟩)
              ⟨w, steinerNode_mem π w ⟨0, card_hyperEdge_pos c w⟩⟩ := by
      intro m
      induction m with
      | zero => exact fun _ => rfl
      | succ m ih =>
        intro hm
        exact ((hedge _ ⟨w, ⟨m, by omega⟩⟩ (Or.inr rfl)).symm.trans
          (hedge _ ⟨w, ⟨m, by omega⟩⟩ (Or.inl rfl))).trans (ih (by omega))
    have hall_eq (w : LiveSignal c) {u v : HyperNode c} (hu : u ∈ hyperEdge c w)
        (hv : v ∈ hyperEdge c w) : val u ⟨w, hu⟩ = val v ⟨w, hv⟩ := by
      obtain ⟨ju, rfl⟩ := exists_steinerNode_eq π hu
      obtain ⟨jv, rfl⟩ := exists_steinerNode_eq π hv
      exact (hconst w ju.val ju.isLt).trans (hconst w jv.val jv.isLt).symm
    have hval_inp (i : LiveInput c) {u : HyperNode c} (hu : u ∈ hyperEdge c (.inl i)) :
        val u ⟨.inl i, hu⟩ = x i.val :=
      (hall_eq (.inl i) hu (inputAnchor_mem c i)).trans (hinp (inputAnchor c i) i rfl)
    have hval_gate : ∀ (m : ℕ) (g : LiveGate c), (g.val : ℕ) = m →
        ∀ {u : HyperNode c} (hu : u ∈ hyperEdge c (.inr g)),
          val u ⟨.inr g, hu⟩ = c.program.trace I x (.gate g.val) := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro g hgm u hu
        rw [hall_eq (.inr g) hu (self_mem_hyperEdge g), hsem (.inl g), c.program.trace_gate]
        refine congrArg _ (funext fun a => heval fun r hr => ?_)
        obtain ⟨w, hw, rfl⟩ := exists_signal_of_arg g hr
        refine ⟨w, hw, rfl, ?_⟩
        rcases w with i | k
        · exact hval_inp i hw
        · have := (rootSignal_gate_rank_le c _ hr).trans_lt
            (c.program.rank_lt_of_lines_eq g.val rfl a)
          simp only [Wire.rank_gate] at this
          exact ih k.val (by omega) k rfl hw
    have hval_true (w : LiveSignal c) {u : HyperNode c} (hu : u ∈ hyperEdge c w) :
        val u ⟨w, hu⟩ = trueRootVal c I x (signalRoot w) := by
      rcases w with i | g
      · exact hval_inp i hu
      · exact hval_gate g.val g rfl hu
    refine ⟨funext fun e =>
        (hedge _ e (Or.inl rfl)).trans (hval_true e.1 (steinerNode_mem π e.1 _)),
      ?_⟩
    have hres := hsem (.inr ())
    dsimp only at hres
    rwa [heval fun r hr => let ⟨w, hw, hwr⟩ := exists_signal_of_output hr
      ⟨w, hw, hwr, hwr ▸ hval_true w hw⟩] at hres
  · rintro ⟨rfl, hacc⟩ u
    refine ⟨fun w => trueRootVal c I x (signalRoot w.val), fun _ _ => rfl, fun _ _ => rfl, ?_⟩
    rcases u with g | ⟨⟩
    · dsimp only
      change c.program.trace I x (.gate g.val) = _
      rw [c.program.trace_gate]
      refine congrArg _ (funext fun a => (heval fun r hr => ?_).symm)
      obtain ⟨w, hw, rfl⟩ := exists_signal_of_arg g hr
      exact ⟨w, hw, rfl, rfl⟩
    · dsimp only
      rwa [heval fun r hr => let ⟨w, hw, hwr⟩ := exists_signal_of_output hr
        ⟨w, hw, hwr, hwr ▸ rfl⟩]

/-- Satisfying assignments of `hyperNetwork c I Acc π` are unique on every input `x`. -/
theorem satisfies_unique {U : Type*} (c : Circuit σ n 1) (I : Interpretation σ U)
    (Acc : Set U) (π : Layout (HyperNode c)) {x : Fin n → U} {α β : SteinerEdge c → U}
    (hα : (hyperNetwork c I Acc π).Satisfies x α)
    (hβ : (hyperNetwork c I Acc π).Satisfies x β) : α = β :=
  ((satisfies_iff_eq_traceSteinerVal c I Acc π x α).mp hα).1.trans
    ((satisfies_iff_eq_traceSteinerVal c I Acc π x β).mp hβ).1.symm

/-- Along every layout `π`, `hyperNetwork c I Acc π` accepts `{x | c.eval I x 0 ∈ Acc}`. -/
@[simp] theorem accepted_hyperNetwork {U : Type*} (c : Circuit σ n 1) (I : Interpretation σ U)
    (Acc : Set U) (π : Layout (HyperNode c)) :
    (hyperNetwork c I Acc π).accepted = {x | c.eval I x 0 ∈ Acc} := by
  ext x
  simp only [Network.accepted, mem_ofPred_eq, satisfies_iff_eq_traceSteinerVal]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨traceSteinerVal c I x, rfl, h⟩⟩

end Cslib.Circuits.Frontier.Hypergraph
