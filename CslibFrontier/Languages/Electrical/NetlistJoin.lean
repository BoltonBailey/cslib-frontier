/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.LinearCircuit

/-!
# Joining netlists at their terminals

A **part** (`Cslib.Electrical.Part`) is a netlist in local names placed in a larger circuit: its
nodes `1, …, nodes` are sent to global nodes by a node map, its input ports to global input ports
by an input map, and an ordered list of its nodes are its **terminals**, the nodes through which
current may enter it from the rest of the circuit. The ground `0` is an implicit terminal of every
part and is sent to the global ground, as in SPICE's `.subckt` semantics.

**Open semantics of a part.** `Cslib.Electrical.Netlist.IsOpenTrajectoryOn c T u φ i s` is the
Kirchhoff semantics `Cslib.Electrical.Netlist.IsTrajectoryOn` with Kirchhoff's current law
dropped at the terminals `T`: every branch obeys its element law, and KCL holds at every other
non-ground node. The current `Netlist.terminalCurrent c i k` that leaves node `k` through the
branches of `c` is then the current that enters the part at terminal `k` from outside.

**The join** (`Cslib.Electrical.IsJoinOn`) of a finite family of parts, with global potentials
`Φ`, is the tuple of part trajectories `(φ p, i p)` such that

* each `(φ p, i p)` is an open trajectory of part `p`, with the inputs of the global input signal;
* every part's potentials are those of `Φ` at the images of its nodes, so the parts agree on the
  potentials of the nodes they share;
* at every non-ground global node, the terminal currents of the parts at the terminals sent to
  that node sum to zero (at a node that is a terminal of one part only, this says that no current
  enters the part there).

This is the interconnection of the parts at their terminals. The renaming of branches into global
names, `b.rename P.node P.input` (`Cslib.Electrical.Branch.rename`), connects the join with a flat
netlist: element laws are preserved by renaming (`Cslib.Electrical.Part.law_rename_iff`), and the
incidence of a renamed branch at a global node is the sum of its incidences at the local nodes
sent there (`Cslib.Electrical.Part.sum_incidence_rename`). The flattening checker
`Cslib.Electrical.Text.Decomposition.check` uses them to prove that a checked decomposition of a
netlist is a join of its parts.

## Main definitions

* `Cslib.Electrical.Part`, `Cslib.Electrical.Part.node`, `Cslib.Electrical.Part.input`,
  `Cslib.Electrical.Part.inputSignal`.
* `Cslib.Electrical.Element.rename`, `Cslib.Electrical.Branch.rename`.
* `Cslib.Electrical.Netlist.terminalCurrent`, `Cslib.Electrical.Netlist.IsOpenTrajectoryOn`.
* `Cslib.Electrical.IsJoinOn`: the join.

## Main results

* `Cslib.Electrical.Netlist.isOpenTrajectoryOn_nil_iff`: with no terminals, the open semantics is
  the Kirchhoff semantics.
* `Cslib.Electrical.Part.law_rename_iff`: renaming preserves element laws.
* `Cslib.Electrical.Part.sum_incidence_rename`: the KCL sum of renamed branches at a global node
  is the sum of the terminal currents at the local nodes sent there.
-/

public section

open Finset

namespace Cslib.Electrical

/-- **A part**: a netlist in local names placed in a larger circuit. Node `k + 1` of the part is
global node `nodeMap[k]`, input port `k` of the part is global input port `inputMap[k]`, and
`terminals` lists the local nodes (`1`-based) through which the part is connected to the rest of
the circuit, in port order. The ground `0` is an implicit terminal and is sent to the ground. -/
structure Part where
  /-- The netlist, in local names. -/
  netlist : Netlist
  /-- The terminals, as local nodes `1, …, netlist.nodes`, in port order. -/
  terminals : List ℕ
  /-- The global node of each local node `1, …, netlist.nodes`, in order. -/
  nodeMap : List ℕ
  /-- The global input port of each local input port `0, …, netlist.inputs - 1`, in order. -/
  inputMap : List ℕ

namespace Part

variable (P : Part)

/-- The global node of local node `k`: `nodeMap[k - 1]` for `1 ≤ k ≤ nodes`, and the ground `0`
otherwise (in particular for the ground `k = 0`). -/
@[expose] def node (k : ℕ) : ℕ :=
  if k ≠ 0 ∧ k ≤ P.netlist.nodes then P.nodeMap.getD (k - 1) 0 else 0

/-- The global input port of a local input port reference: `inputMap[k]` for `some k` with
`k < inputs`, and `none` otherwise. -/
@[expose] def input (o : Option ℕ) : Option ℕ :=
  o.bind fun k => if k < P.netlist.inputs then P.inputMap[k]? else none

/-- The input signal of the part: the global input signal `u` at the images of its input
ports. -/
@[expose] def inputSignal {m : ℕ} (u : ℝ → Fin m → ℝ) (t : ℝ) (k : Fin P.netlist.inputs) : ℝ :=
  inputValue (u t) (P.input (some k))

/-- An input reference has the same value in the part's input signal as its image in the
global one. -/
theorem inputValue_inputSignal {m : ℕ} (u : ℝ → Fin m → ℝ) (t : ℝ) (o : Option ℕ) :
    inputValue (P.inputSignal u t) o = inputValue (u t) (P.input o) := by
  rcases o with _ | k
  · rfl
  · by_cases hk : k < P.netlist.inputs
    · simp [inputValue, hk, inputSignal]
    · simp [inputValue, hk, input]

/-- If the part's potentials are those of `Φ` at the images of its nodes, then so is the
potential of every local node, including the ground and nodes out of range. -/
theorem potential_eq {α : Type*} [Zero α] {n : ℕ} {φ : Fin P.netlist.nodes → α} {Φ : Fin n → α}
    (h : ∀ k : Fin P.netlist.nodes, φ k = potential Φ (P.node ((k : ℕ) + 1))) (k : ℕ) :
    potential φ k = potential Φ (P.node k) := by
  by_cases hk : k ≠ 0 ∧ k - 1 < P.netlist.nodes
  · have e : potential φ k = φ ⟨k - 1, hk.2⟩ := by simp [potential, hk]
    rw [e, h]
    have : (⟨k - 1, hk.2⟩ : Fin P.netlist.nodes).val + 1 = k := by simp only; omega
    rw [this]
  · have e : potential φ k = 0 := by simp [potential, hk]
    have hn : P.node k = 0 := by
      have : ¬ (k ≠ 0 ∧ k ≤ P.netlist.nodes) := by omega
      simp [node, this]
    rw [e, hn]
    simp [potential]

end Part

/-- The element with its control nodes renamed by `node` and its input port by `input`. Values
are unchanged. A part renames by `Cslib.Electrical.Part.node` and `Cslib.Electrical.Part.input`. -/
@[expose] def Element.rename (node : ℕ → ℕ) (input : Option ℕ → Option ℕ) : Element → Element
  | .resistor R => .resistor R
  | .capacitor C => .capacitor C
  | .inductor L => .inductor L
  | .voltageSource E o => .voltageSource E (input o)
  | .currentSource J o => .currentSource J (input o)
  | .vccs g cp cn => .vccs g (node cp) (node cn)
  | .vcvs μ cp cn => .vcvs μ (node cp) (node cn)

/-- The branch with its terminals and control nodes renamed by `node` and its input port by
`input`. A part `P` renames its branches into global names by `b.rename P.node P.input`. -/
@[expose] def Branch.rename (node : ℕ → ℕ) (input : Option ℕ → Option ℕ) (b : Branch) : Branch :=
  ⟨node b.pos, node b.neg, b.elem.rename node input⟩

namespace Netlist

variable (c : Netlist)

/-- The current leaving node `k` through the branches of `c`, for branch currents `i`: for a
part, the current that enters it at terminal `k` from the rest of the circuit. The currents are
real (DC and time-domain semantics) or complex phasors. -/
@[expose] def terminalCurrent {K : Type*} [DivisionRing K] (i : Fin c.branches.length → K)
    (k : ℕ) : K :=
  ∑ b, ((c.branches.get b).incidence k : K) * i b

/-- **Open Kirchhoff semantics** with terminals `T`: every branch obeys its element law, and
Kirchhoff's current law holds at every non-ground node that is not a terminal. With `T = []` this
is `Netlist.IsTrajectoryOn` (`Netlist.isOpenTrajectoryOn_nil_iff`). -/
structure IsOpenTrajectoryOn (T : List ℕ) (u : ℝ → Fin c.inputs → ℝ) (φ : ℝ → Fin c.nodes → ℝ)
    (i : ℝ → Fin c.branches.length → ℝ) (s : Set ℝ) : Prop where
  /-- Kirchhoff's current law at each node `k + 1` that is not a terminal. -/
  kcl : ∀ t ∈ s, ∀ k : Fin c.nodes, (k : ℕ) + 1 ∉ T → c.terminalCurrent (i t) ((k : ℕ) + 1) = 0
  /-- The element law of each branch. -/
  law : ∀ t ∈ s, ∀ b, (c.branches.get b).elem.Law
    (fun τ => potential (φ τ) (c.branches.get b).pos - potential (φ τ) (c.branches.get b).neg)
    (fun τ => i τ b) φ u s t

variable {c}

/-- Without terminals, the open semantics is the Kirchhoff semantics. -/
theorem isOpenTrajectoryOn_nil_iff {u : ℝ → Fin c.inputs → ℝ} {φ : ℝ → Fin c.nodes → ℝ}
    {i : ℝ → Fin c.branches.length → ℝ} {s : Set ℝ} :
    c.IsOpenTrajectoryOn [] u φ i s ↔ c.IsTrajectoryOn u φ i s :=
  ⟨fun h => ⟨fun t ht k => h.kcl t ht k List.not_mem_nil, h.law⟩,
    fun h => ⟨fun t ht k _ => h.kcl t ht k, h.law⟩⟩

/-- At a time of `s`, an open trajectory has zero terminal current at its non-terminal nodes, so
a sum of terminal currents over a set of local nodes is the sum over its terminals. -/
theorem IsOpenTrajectoryOn.sum_terminalCurrent_filter {T : List ℕ} {u : ℝ → Fin c.inputs → ℝ}
    {φ : ℝ → Fin c.nodes → ℝ} {i : ℝ → Fin c.branches.length → ℝ} {s : Set ℝ}
    (h : c.IsOpenTrajectoryOn T u φ i s) {t : ℝ} (ht : t ∈ s) (q : Fin c.nodes → Prop)
    [DecidablePred q] :
    ∑ k ∈ univ.filter q, c.terminalCurrent (i t) ((k : ℕ) + 1) =
      ∑ k ∈ univ.filter (fun k : Fin c.nodes => (k : ℕ) + 1 ∈ T ∧ q k),
        c.terminalCurrent (i t) ((k : ℕ) + 1) := by
  rw [← sum_filter_add_sum_filter_not (univ.filter q) (fun k : Fin c.nodes => (k : ℕ) + 1 ∈ T),
    sum_eq_zero (s := (univ.filter q).filter _) fun k hk => h.kcl t ht k (mem_filter.1 hk).2,
    add_zero, filter_filter]
  exact sum_congr (by ext k; simp [and_comm]) fun _ _ => rfl

end Netlist

/-- **The join of parts at their terminals**, with global node potentials `Φ` on `n` non-ground
nodes and the global input signal `u`: part trajectories `(φ p, i p)` such that

* each is an open trajectory of its part (KCL at its non-terminal nodes, every element law), with
  the part's input signal `(P p).inputSignal u`;
* the potentials of every part are those of `Φ` at the images of its nodes (so parts agree on the
  potentials of shared nodes);
* at every non-ground global node `g + 1`, the terminal currents of the parts at their terminals
  sent to `g + 1` sum to zero. -/
structure IsJoinOn {ι : Type*} [Fintype ι] (P : ι → Part) (n : ℕ) {m : ℕ} (u : ℝ → Fin m → ℝ)
    (Φ : ℝ → Fin n → ℝ) (φ : ∀ p, ℝ → Fin (P p).netlist.nodes → ℝ)
    (i : ∀ p, ℝ → Fin (P p).netlist.branches.length → ℝ) (s : Set ℝ) : Prop where
  /-- Each part follows an open trajectory. -/
  part : ∀ p, (P p).netlist.IsOpenTrajectoryOn (P p).terminals ((P p).inputSignal u) (φ p) (i p) s
  /-- The potentials of each part are the global potentials at the images of its nodes. -/
  potential_eq : ∀ p t (k : Fin (P p).netlist.nodes),
    φ p t k = potential (Φ t) ((P p).node ((k : ℕ) + 1))
  /-- The terminal currents at each non-ground global node sum to zero. -/
  kcl : ∀ t ∈ s, ∀ g : Fin n, ∑ p, ∑ k ∈ univ.filter (fun k : Fin (P p).netlist.nodes =>
      (k : ℕ) + 1 ∈ (P p).terminals ∧ (P p).node ((k : ℕ) + 1) = (g : ℕ) + 1),
    (P p).netlist.terminalCurrent (i p t) ((k : ℕ) + 1) = 0

namespace Part

variable (P : Part)

/-- **Renaming preserves element laws.** If the part's potentials `φ` are those of `Φ` at the
images of its nodes, then a branch of the part obeys its element law, with the part's input
signal, exactly when its renaming obeys its law with the global potentials and input signal. -/
theorem law_rename_iff {n m : ℕ} {Φ : ℝ → Fin n → ℝ} {φ : ℝ → Fin P.netlist.nodes → ℝ}
    (h : ∀ τ (k : Fin P.netlist.nodes), φ τ k = potential (Φ τ) (P.node ((k : ℕ) + 1)))
    (u : ℝ → Fin m → ℝ) (b : Branch) (i : ℝ → ℝ) (s : Set ℝ) (t : ℝ) :
    (b.rename P.node P.input).elem.Law
        (fun τ => potential (Φ τ) (b.rename P.node P.input).pos -
          potential (Φ τ) (b.rename P.node P.input).neg) i Φ u s t ↔
      b.elem.Law (fun τ => potential (φ τ) b.pos - potential (φ τ) b.neg) i φ
        (P.inputSignal u) s t := by
  have hφ : ∀ τ k, potential (φ τ) k = potential (Φ τ) (P.node k) :=
    fun τ => P.potential_eq (h τ)
  have hv : (fun τ => potential (φ τ) b.pos - potential (φ τ) b.neg) =
      fun τ => potential (Φ τ) (b.rename P.node P.input).pos -
        potential (Φ τ) (b.rename P.node P.input).neg := by
    funext τ
    simp only [hφ, Branch.rename]
  rw [hv]
  rcases b with ⟨pos, neg, e⟩
  cases e <;>
    simp only [Branch.rename, Element.rename, Element.Law, hφ, inputValue_inputSignal]

/-- The indicator of `x = k + 1`, summed over the local nodes `k + 1` sent to a non-ground global
node `g`, is the indicator of `P.node x = g`. -/
private theorem sum_filter_indicator {g : ℕ} (hg : g ≠ 0) (x : ℕ) :
    ∑ k ∈ univ.filter (fun k : Fin P.netlist.nodes => P.node ((k : ℕ) + 1) = g),
      (if x = (k : ℕ) + 1 then (1 : ℚ) else 0) = if P.node x = g then 1 else 0 := by
  rw [sum_filter]
  by_cases hx : x ≠ 0 ∧ x ≤ P.netlist.nodes
  · rw [sum_eq_single (⟨x - 1, by omega⟩ : Fin P.netlist.nodes)]
    · have : x - 1 + 1 = x := by omega
      simp [this]
    · intro k _ hk
      have : x ≠ (k : ℕ) + 1 := fun h => hk (Fin.ext (by simp; omega))
      simp [this]
    · simp
  · have hn : P.node x = 0 := by simp [node, hx]
    have hg' : ¬ (0 = g) := Ne.symm hg
    simp only [hn, hg', ↓reduceIte]
    refine sum_eq_zero fun k _ => ?_
    have : x ≠ (k : ℕ) + 1 := fun h => hx ⟨by omega, by have := k.isLt; omega⟩
    simp [this]

/-- The incidence of a renamed branch at a non-ground global node `g` is the sum of the
incidences of the branch at the local nodes sent to `g`. -/
theorem incidence_rename (b : Branch) {g : ℕ} (hg : g ≠ 0) :
    (b.rename P.node P.input).incidence g =
      ∑ k ∈ univ.filter (fun k : Fin P.netlist.nodes => P.node ((k : ℕ) + 1) = g),
        b.incidence ((k : ℕ) + 1) := by
  simp only [Branch.incidence, sum_sub_distrib]
  rw [P.sum_filter_indicator hg, P.sum_filter_indicator hg]
  simp only [Branch.rename, eq_comm]

/-- **The KCL sum of renamed branches.** At a non-ground global node `g`, the currents leaving `g`
through the renamed branches of the part sum to the terminal currents of the part at the local
nodes sent to `g`. -/
theorem sum_incidence_rename {K : Type*} [DivisionRing K] [CharZero K]
    (i : Fin P.netlist.branches.length → K) {g : ℕ} (hg : g ≠ 0) :
    ∑ l, (((P.netlist.branches.get l).rename P.node P.input).incidence g : K) * i l =
      ∑ k ∈ univ.filter (fun k : Fin P.netlist.nodes => P.node ((k : ℕ) + 1) = g),
        P.netlist.terminalCurrent i ((k : ℕ) + 1) := by
  simp only [P.incidence_rename _ hg, Rat.cast_sum, sum_mul, Netlist.terminalCurrent]
  exact sum_comm

end Part

end Cslib.Electrical
