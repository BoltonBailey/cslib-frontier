/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPrevConsumer

/-!
# Building circuit DAGs node by node

A large `Dag` with shared subcircuits is built by appending one node at a time. A `DagState`
holds the nodes appended so far, and `DagState.push` appends one more. Appending never changes
an earlier node, so `DagState.Extends` is the prefix order on node lists. The code of a node
depends only on the nodes up to it (`Dag.code_eq_of_isPrefix`), so every realization proved for
an earlier node survives all later appends.

`DagState.Valid` combines `Dag.ChildrenEarlier` with the wire-range invariant `Dag.WiresBounded`.
For each `DagNode` constructor other than `gen` there is one lemma: appending the node to a valid
state whose children realize circuits gives a valid state in which the new node realizes the
circuit built from them. `DagState.push_wire_of_realizes` and `DagState.push_subst_of_realizes`
take the realization of a wiring or substitution node as a hypothesis instead.

## Main definitions

* `DagState`: the nodes appended so far. `DagState.push` appends a node and returns its index,
  and `DagState.toDag` packages the nodes with a root.
* `DagState.Valid`: children precede parents and wires are in range.
* `DagState.Has`: a node of the state realizes a given circuit.
* `DagState.Extends`: one state is obtained from another by appending nodes.

## Main results

* `DagState.push_leaf`, `DagState.push_wire`, `DagState.push_subst`,
  `DagState.push_propagate`, `DagState.push_comp`, `DagState.push_append`,
  `DagState.push_replicate`, `DagState.push_parallel`, `DagState.push_pi`,
  `DagState.push_balanced`: appending a node to a valid state gives a valid state in which the
  new node realizes the corresponding circuit.
* `DagState.push_wire_of_realizes`, `DagState.push_subst_of_realizes`: appending a wiring or
  substitution node to a valid state keeps it valid.
* `DagState.push_comp_castAdd_append_natAdd`: on a valid state, four appended nodes apply a circuit
  to the first inputs and forward the rest.
* `DagState.Extends.has`: realizations survive appending.
* `DagState.toDag_realizes`, `DagState.toDag_wiresBounded`: realizations and the wire-range
  invariant hold whatever the root.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

/-- The nodes of a `Dag` appended so far, in order. -/
structure DagState (W S F : Type*) where
  /-- The nodes, in the order in which they were appended. -/
  nodes : List (DagNode W S F)

namespace DagState

variable {W S F : Type*}

/-- The state with no nodes. -/
def empty : DagState W S F := ⟨[]⟩

/-- The `Dag` of the nodes of `s` with root `root`. -/
def toDag (s : DagState W S F) (root : ℕ) : Dag W S F := ⟨s.nodes, root⟩

/-- Children precede parents in `s`. -/
def WF (s : DagState W S F) : Prop := (s.toDag 0).ChildrenEarlier

/-- `s₂` is obtained from `s₁` by appending nodes. -/
def Extends (s₁ s₂ : DagState W S F) : Prop := s₁.nodes <+: s₂.nodes

/-- Append the node `x`, and return the new state and the index of `x` in it. -/
def push (s : DagState W S F) (x : DagNode W S F) : DagState W S F × ℕ :=
  (⟨s.nodes ++ [x]⟩, s.nodes.length)

variable [DagWireMap W] [DagSubstMap S] [DagCodeFamily F]

/-- The wire ranges and arities of the nodes of `s` are consistent, as in `Dag.WiresBounded`. -/
def WiresBounded (s : DagState W S F) : Prop := (s.toDag 0).WiresBounded

/-- The invariant kept by every builder step: children precede parents and wires are in range. -/
def Valid (s : DagState W S F) : Prop := s.WF ∧ s.WiresBounded

/-- Node `i` of `s` realizes the circuit `C`. -/
def Has (s : DagState W S F) (i : ℕ) {n m : ℕ} (C : Circuit signature n m) : Prop :=
  (s.toDag 0).Realizes i C

/-! ### Basic properties of `empty`, `Extends`, `push` and `Has` -/

/-- The empty state is valid. -/
theorem empty_valid : (empty : DagState W S F).Valid := by
  refine ⟨fun i hi => by simp [empty, toDag] at hi, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 6
  · intro i
    rw [Dag.code_of_getElem?_eq_none _ (by simp [empty, toDag])]
    exact ⟨fun _ h => by simp [argWires] at h, fun _ h => by simp at h⟩
  all_goals
    intros
    simp [empty, toDag] at *

omit [DagWireMap W] [DagSubstMap S] [DagCodeFamily F] in
/-- Every state extends itself. -/
theorem Extends.refl (s : DagState W S F) : s.Extends s := List.prefix_refl _

omit [DagWireMap W] [DagSubstMap S] [DagCodeFamily F] in
/-- Extension is transitive. -/
theorem Extends.trans {s₁ s₂ s₃ : DagState W S F} (h₁₂ : s₁.Extends s₂) (h₂₃ : s₂.Extends s₃) :
    s₁.Extends s₃ :=
  List.IsPrefix.trans h₁₂ h₂₃

omit [DagWireMap W] [DagSubstMap S] [DagCodeFamily F] in
/-- Appending adds one node. -/
theorem push_length (s : DagState W S F) (x : DagNode W S F) :
    (s.push x).1.nodes.length = s.nodes.length + 1 := by
  simp [push]

omit [DagWireMap W] [DagSubstMap S] [DagCodeFamily F] in
/-- The appended node gets the first free index. -/
theorem push_index (s : DagState W S F) (x : DagNode W S F) : (s.push x).2 = s.nodes.length :=
  rfl

omit [DagWireMap W] [DagSubstMap S] [DagCodeFamily F] in
/-- The index of the appended node is in range. -/
theorem push_lt (s : DagState W S F) (x : DagNode W S F) :
    (s.push x).2 < (s.push x).1.nodes.length := by
  simp [push]

omit [DagWireMap W] [DagSubstMap S] [DagCodeFamily F] in
/-- The appended node sits at the returned index. -/
theorem push_getElem?_self (s : DagState W S F) (x : DagNode W S F) :
    (s.push x).1.nodes[(s.push x).2]? = some x := by
  simp [push]

omit [DagWireMap W] [DagSubstMap S] [DagCodeFamily F] in
/-- Appending extends the state. -/
theorem push_extends (s : DagState W S F) (x : DagNode W S F) : s.Extends (s.push x).1 :=
  List.prefix_append _ _

/-- Add the extension to the validity and realization proved for one append. The node is
inferred from the supplied proof. -/
theorem push_with_extension {s : DagState W S F} {x : DagNode W S F} {n m : ℕ}
    {C : Circuit signature n m}
    (step : (s.push x).1.Valid ∧ (s.push x).1.Has (s.push x).2 C) :
    s.Extends (s.push x).1 ∧ (s.push x).1.Valid ∧ (s.push x).1.Has (s.push x).2 C :=
  ⟨push_extends s x, step⟩

/-- A node realizing a circuit is present. -/
theorem Has.lt_length {s : DagState W S F} {i n m : ℕ} {C : Circuit signature n m}
    (h : s.Has i C) : i < s.nodes.length := by
  obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.1 h.inputs
  exact (List.getElem?_eq_some_iff.1 hx).1

/-- A node realizing a circuit has the circuit's input count. -/
private theorem Has.inputs_eq {s : DagState W S F} {i n m : ℕ} {C : Circuit signature n m}
    (h : s.Has i C) : (s.toDag 0).inputs i = n := by
  rw [Dag.inputs, h.inputs]
  rfl

/-- A realization transfers to a circuit with equal input count and equal code. -/
theorem Has.congr_inputs {s : DagState W S F} {i n n' m m' : ℕ}
    {C : Circuit signature n m} {C' : Circuit signature n' m'}
    (h : s.Has i C) (hn : n = n') (hcode : C.code = C'.code) : s.Has i C' :=
  ⟨h.inputs.trans (congrArg some hn), h.code.trans hcode⟩

/-! ### Extension preserves earlier nodes -/

omit [DagWireMap W] [DagSubstMap S] [DagCodeFamily F] in
private theorem Extends.getElem? {s₁ s₂ : DagState W S F} (h : s₁.Extends s₂) {i : ℕ}
    (hi : i < s₁.nodes.length) : s₂.nodes[i]? = s₁.nodes[i]? :=
  (List.prefix_iff_getElem?.1 h i hi).trans (List.getElem?_eq_getElem hi).symm

omit [DagWireMap W] [DagSubstMap S] [DagCodeFamily F] in
private theorem Extends.inputs_eq {s₁ s₂ : DagState W S F} (h : s₁.Extends s₂) {i : ℕ}
    (hi : i < s₁.nodes.length) : (s₂.toDag 0).inputs i = (s₁.toDag 0).inputs i := by
  simp only [Dag.inputs, toDag, h.getElem? hi]

private theorem Extends.code_eq {s₁ s₂ : DagState W S F} (h : s₁.Extends s₂) {i : ℕ}
    (hi : i < s₁.nodes.length) : (s₂.toDag 0).code i = (s₁.toDag 0).code i :=
  Dag.code_eq_of_isPrefix (D := s₁.toDag 0) (D' := s₂.toDag 0) h hi

/-- Realizations survive extension. -/
theorem Extends.has {s₁ s₂ : DagState W S F} (h : s₁.Extends s₂) {i n m : ℕ}
    {C : Circuit signature n m} (hC : s₁.Has i C) : s₂.Has i C :=
  ⟨(congrArg (Option.map DagNode.inputs) (h.getElem? hC.lt_length)).trans hC.inputs,
    (h.code_eq hC.lt_length).trans hC.code⟩

/-! ### Changing the root -/

private theorem code_toDag (s : DagState W S F) (r : ℕ) :
    (s.toDag r).code = (s.toDag 0).code := by
  funext i
  by_cases hi : i < s.nodes.length
  · exact Dag.code_eq_of_isPrefix (D := s.toDag 0) (D' := s.toDag r) (List.prefix_refl _) hi
  · have hnone (r' : ℕ) : (s.toDag r').nodes[i]? = none := List.getElem?_eq_none (by
      simpa [toDag] using hi)
    rw [Dag.code_of_getElem?_eq_none _ (hnone r), Dag.code_of_getElem?_eq_none _ (hnone 0)]

/-- The wire-range invariant holds whatever the root. -/
theorem toDag_wiresBounded {s : DagState W S F} (h : s.WiresBounded) (r : ℕ) :
    (s.toDag r).WiresBounded := by
  have hcode := code_toDag s r
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, h₇, h₈, h₉, h₁₀, h₁₁⟩ := h
  exact ⟨⟨fun i n d c hx => by rw [hcode]; exact h₁ i n d c hx, h₂, h₃, h₄, h₅,
    fun i n op unit k fam hx hk => by rw [hcode]; exact h₆ i n op unit k fam hx hk⟩,
    fun i => by rw [hcode]; exact h₇ i, h₈,
    fun i n op unit fam hx => by rw [hcode]; exact h₉ i n op unit fam hx, h₁₀, h₁₁⟩

/-- A realization holds whatever the root. -/
theorem toDag_realizes {s : DagState W S F} {i n m : ℕ} {C : Circuit signature n m}
    (h : s.Has i C) (r : ℕ) : (s.toDag r).Realizes i C :=
  ⟨h.inputs, (Dag.code_eq_of_isPrefix (D := s.toDag 0) (D' := s.toDag r) (List.prefix_refl _)
    h.lt_length).trans h.code⟩

/-! ### Appending one node -/

omit [DagWireMap W] [DagSubstMap S] [DagCodeFamily F] in
private theorem push_wf {s : DagState W S F} (hWF : s.WF) {x : DagNode W S F}
    (hch : ∀ j ∈ x.children, j < s.nodes.length) : (s.push x).1.WF := by
  intro i hi j hj
  dsimp only [toDag, push] at hi hj
  by_cases hilt : i < s.nodes.length
  · rw [List.getElem_append_left hilt] at hj
    exact hWF i hilt j hj
  · have : i = s.nodes.length := by
      simp only [List.length_append, List.length_singleton] at hi
      omega
    subst this
    exact hch j (by simpa using hj)

/-- The conditions on the earlier nodes under which appending `x` keeps the arity and wire-range
agreements of `Dag.WiresBounded`. -/
private def NodeCompat (s : DagState W S F) : DagNode W S F → Prop
  | .comp n d c =>
      (s.toDag 0).inputs c = n ∧ (s.toDag 0).inputs d = ((s.toDag 0).code c).2.length
  | .append n c d => (s.toDag 0).inputs c = n ∧ (s.toDag 0).inputs d = n
  | .replicate n _ c => (s.toDag 0).inputs c = n
  | .parallel n p a b => (s.toDag 0).inputs a = n ∧ (s.toDag 0).inputs b = p
  | .balanced n op unit k fam =>
      (s.toDag 0).inputs unit = n ∧
        (s.toDag 0).inputs op = ((s.toDag 0).code op).2.length + ((s.toDag 0).code op).2.length ∧
        (∀ t < k, CodeBounded n (DagCodeFamily.member fam t) ∧
          (DagCodeFamily.member fam t).2.length = ((s.toDag 0).code op).2.length)
  | .pi n k fam => ∀ t < k, CodeBounded n (DagCodeFamily.member fam t)
  | .subst n m ρ => ∀ o < m, ∀ p, DagSubstMap.subst ρ o = .inl p → p < n
  | _ => True

omit [DagWireMap W] [DagSubstMap S] [DagCodeFamily F] in
/-- A node of the extended state is an earlier node or the appended one, and its children are
earlier nodes. -/
private theorem push_lookup {s : DagState W S F} (hWF : s.WF) {x y : DagNode W S F} {i : ℕ}
    (hch : ∀ j ∈ x.children, j < s.nodes.length)
    (hy : ((s.push x).1.toDag 0).nodes[i]? = some y) :
    (∀ j ∈ y.children, j < s.nodes.length) ∧ ((s.toDag 0).nodes[i]? = some y ∨ x = y) := by
  rcases lt_trichotomy i s.nodes.length with hlt | rfl | hgt
  · rw [show ((s.push x).1.toDag 0).nodes[i]? = (s.toDag 0).nodes[i]? from
      (push_extends s x).getElem? hlt] at hy
    exact ⟨fun _ hj => lt_trans (hWF.lt hy hj) hlt, .inl hy⟩
  · have heq : x = y := Option.some.inj ((push_getElem?_self s x).symm.trans hy)
    exact ⟨heq ▸ hch, .inr heq⟩
  · have hlen : ((s.push x).1.toDag 0).nodes.length ≤ i := by
      simp only [toDag, push, List.length_append, List.length_singleton]
      omega
    rw [List.getElem?_eq_none hlen] at hy
    cases hy

/-- The arity agreements of `Dag.GateOutputArities` survive appending a compatible node. -/
private theorem push_gateOutputArities {s : DagState W S F} (hV : s.Valid) {x : DagNode W S F}
    (hch : ∀ j ∈ x.children, j < s.nodes.length) (hcompat : NodeCompat s x) :
    ((s.push x).1.toDag 0).GateOutputArities := by
  have hext := push_extends s x
  obtain ⟨⟨oldComp, oldApp, oldRep, oldPar, oldEmpty, oldJoin⟩, -⟩ := hV.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i n d c hx
    obtain ⟨hlt, h⟩ := push_lookup hV.1 hch hx
    simp (disch := exact hlt _ <| by simp [DagNode.children]) only [hext.inputs_eq,
      hext.code_eq]
    exact h.elim (oldComp i n d c) fun e => by subst e; exact hcompat
  · intro i n c d hx
    obtain ⟨hlt, h⟩ := push_lookup hV.1 hch hx
    simp (disch := exact hlt _ <| by simp [DagNode.children]) only [hext.inputs_eq]
    exact h.elim (oldApp i n c d) fun e => by subst e; exact hcompat
  · intro i n k c hx
    obtain ⟨hlt, h⟩ := push_lookup hV.1 hch hx
    simp (disch := exact hlt _ <| by simp [DagNode.children]) only [hext.inputs_eq]
    exact h.elim (oldRep i n k c) fun e => by subst e; exact hcompat
  · intro i n p a b hx
    obtain ⟨hlt, h⟩ := push_lookup hV.1 hch hx
    simp (disch := exact hlt _ <| by simp [DagNode.children]) only [hext.inputs_eq]
    exact h.elim (oldPar i n p a b) fun e => by subst e; exact hcompat
  · intro i n op unit fam hx
    obtain ⟨hlt, h⟩ := push_lookup hV.1 hch hx
    simp (disch := exact hlt _ <| by simp [DagNode.children]) only [hext.inputs_eq]
    exact h.elim (oldEmpty i n op unit fam) fun e => by subst e; exact hcompat.1
  · intro i n op unit k fam hx hk
    obtain ⟨hlt, h⟩ := push_lookup hV.1 hch hx
    simp (disch := exact hlt _ <| by simp [DagNode.children]) only [hext.inputs_eq,
      hext.code_eq]
    exact h.elim (fun e => oldJoin i n op unit k fam e hk) fun e => by
      subst e; exact ⟨hcompat.2.1, fun t ht => (hcompat.2.2 t ht).2⟩

/-- Appending a node whose children are earlier nodes, which is compatible with them and realizes
`C`, keeps the state valid. -/
private theorem push_of_realizes {s : DagState W S F} (hV : s.Valid) {x : DagNode W S F} {m : ℕ}
    {C : Circuit signature x.inputs m}
    (hch : ∀ j ∈ x.children, j < s.nodes.length)
    (hR : ((s.push x).1.toDag 0).Realizes (s.push x).2 C)
    (hcompat : NodeCompat s x) :
    (s.push x).1.Valid ∧ (s.push x).1.Has (s.push x).2 C := by
  have hext := push_extends s x
  have hWF := hV.1
  obtain ⟨-, oldCode, oldBal, oldSingle, oldPi, oldSub⟩ := hV.2
  refine ⟨⟨push_wf hWF hch, ⟨push_gateOutputArities hV hch hcompat, ?_, ?_, ?_, ?_, ?_⟩⟩, hR⟩
  · intro i
    rcases lt_trichotomy i s.nodes.length with hlt | rfl | hgt
    · rw [hext.inputs_eq hlt, hext.code_eq hlt]
      exact oldCode i
    · rw [← push_index s x, Has.inputs_eq hR, hR.code]
      exact codeBounded_circuit _
    · have hlen : ((s.push x).1.toDag 0).nodes.length ≤ i := by
        simp only [toDag, push, List.length_append, List.length_singleton]
        omega
      rw [Dag.code_of_getElem?_eq_none _ (List.getElem?_eq_none hlen)]
      exact ⟨fun _ h => by simp [argWires] at h, fun _ h => by simp at h⟩
  · intro i n op unit k fam hx
    exact (push_lookup hWF hch hx).2.elim (oldBal i n op unit k fam) fun e => by
      subst e; exact fun t ht => (hcompat.2.2 t ht).1
  · intro i n op unit fam hx
    obtain ⟨hlt, h⟩ := push_lookup hWF hch hx
    simp (disch := exact hlt _ <| by simp [DagNode.children]) only [hext.inputs_eq,
      hext.code_eq]
    exact h.elim (oldSingle i n op unit fam) fun e => by
      subst e; exact ⟨hcompat.2.1, (hcompat.2.2 0 Nat.one_pos).2⟩
  · intro i n k fam hx
    exact (push_lookup hWF hch hx).2.elim (oldPi i n k fam) fun e => by subst e; exact hcompat
  · intro i n m ρ hx
    exact (push_lookup hWF hch hx).2.elim (oldSub i n m ρ) fun e => by subst e; exact hcompat

/-! ### One lemma per node constructor -/

/-- On a valid state, appending a leaf storing the code of `C` realizes `C` and keeps the state
valid. -/
theorem push_leaf {s : DagState W S F} (hV : s.Valid) {n m : ℕ} (C : Circuit signature n m) :
    let res := s.push (.leaf n C.code)
    res.1.Valid ∧ res.1.Has res.2 C :=
  push_of_realizes hV (by simp [DagNode.children]) (Dag.realizes_leaf (push_getElem?_self s _))
    trivial

/-- On a valid state, appending a wiring node that realizes `C` keeps the state valid. The
conclusion restates the realization, in the shape of the other `push_*` lemmas. -/
theorem push_wire_of_realizes {s : DagState W S F} (hV : s.Valid) {n m : ℕ} (f : W)
    (C : Circuit signature n m)
    (hR : (s.push (.wire n m f)).1.Has (s.push (.wire n m f)).2 C) :
    let res := s.push (.wire n m f)
    res.1.Valid ∧ res.1.Has res.2 C :=
  push_of_realizes hV (by simp [DagNode.children]) hR trivial

/-- On a valid state, appending a wiring node whose map selects the wires of `g` realizes
`Circuit.wiring` and keeps the state valid. -/
theorem push_wire {s : DagState W S F} (hV : s.Valid) {n m : ℕ} (f : W) (g : Fin m → Fin n)
    (hg : ∀ j : Fin m, DagWireMap.wire f j = (g j).val) :
    let res := s.push (.wire n m f)
    res.1.Valid ∧ res.1.Has res.2 (Circuit.wiring signature g) :=
  push_wire_of_realizes hV f _ (Dag.realizes_wiring g (push_getElem?_self s _) hg)

/-- On a valid state, appending the identity wiring realizes `Circuit.id` and keeps the state
valid. -/
theorem push_id {s : DagState WireExpr S F} (hV : s.Valid) (n : ℕ) :
    let res := s.push (.wire n n WireExpr.idE)
    res.1.Valid ∧ res.1.Has res.2 (Circuit.id signature n) := by
  simpa only [Circuit.id] using push_wire hV WireExpr.idE (id : Fin n → Fin n) (fun _ => by simp)

/-- On a valid state, appending the identity wiring onto the first `m` of `m + n` inputs realizes
the wiring `Fin.castAdd n` and keeps the state valid. -/
theorem push_wire_castAdd {s : DagState WireExpr S F} (hV : s.Valid) (m n : ℕ) :
    let res := s.push (.wire (m + n) m WireExpr.idE)
    res.1.Valid ∧
      res.1.Has res.2 (Circuit.wiring signature (Fin.castAdd n : Fin m → Fin (m + n))) :=
  push_wire hV WireExpr.idE (Fin.castAdd n) (fun _ => by simp)

/-- On a valid state, appending the shift by `m` onto the last `n` of `m + n` inputs realizes the
wiring `Fin.natAdd m` and keeps the state valid. -/
theorem push_wire_natAdd {s : DagState WireExpr S F} (hV : s.Valid) (m n : ℕ) :
    let res := s.push (.wire (m + n) n (WireExpr.shiftE m))
    res.1.Valid ∧
      res.1.Has res.2 (Circuit.wiring signature (Fin.natAdd m : Fin n → Fin (m + n))) :=
  push_wire hV (WireExpr.shiftE m) (Fin.natAdd m) (fun _ => by simp [Nat.add_comm])

/-- On a valid state, appending a substitution node that realizes `C` and selects only inputs
below `n` keeps the state valid. The conclusion restates the realization, in the shape of the
other `push_*` lemmas. -/
theorem push_subst_of_realizes {s : DagState W S F} (hV : s.Valid) {n m : ℕ} (ρ : S)
    (C : Circuit signature n m)
    (hR : (s.push (.subst n m ρ)).1.Has (s.push (.subst n m ρ)).2 C)
    (hinl : ∀ o < m, ∀ p, DagSubstMap.subst ρ o = .inl p → p < n) :
    let res := s.push (.subst n m ρ)
    res.1.Valid ∧ res.1.Has res.2 C :=
  push_of_realizes hV (by simp [DagNode.children]) hR hinl

/-- On a valid state, appending a substitution node that agrees with `σ` realizes
`substituteCircuit σ` and keeps the state valid. -/
theorem push_subst {s : DagState W S F} (hV : s.Valid) {n m : ℕ} (ρ : S)
    (σ : Fin m → Fin n ⊕ Bool) (hσ : ∀ j : Fin m, DagSubstMap.subst ρ j = (σ j).map Fin.val id) :
    let res := s.push (.subst n m ρ)
    res.1.Valid ∧ res.1.Has res.2 (substituteCircuit σ) := by
  refine push_subst_of_realizes hV ρ _ (Dag.realizes_subst σ (push_getElem?_self s _) hσ) ?_
  intro o ho p hp
  have h := hp ▸ hσ ⟨o, ho⟩
  cases hs : σ ⟨o, ho⟩ <;> simp_all

/-- On a valid state, appending a propagation node realizes `propagateCircuit` and keeps the
state valid. -/
theorem push_propagate {s : DagState W S F} (hV : s.Valid) (count : ℕ) :
    let res := s.push (.propagate count)
    res.1.Valid ∧ res.1.Has res.2 (propagateCircuit count) :=
  push_of_realizes hV (by simp [DagNode.children])
    (Dag.realizes_propagate (push_getElem?_self s _)) trivial

/-- On a valid state, appending the composition of nodes realizing `C₁` and `C₂` realizes
`C₂.comp C₁` and keeps the state valid. -/
theorem push_comp {s : DagState W S F} (hV : s.Valid) {n m p c d : ℕ}
    {C₁ : Circuit signature n m} {C₂ : Circuit signature m p}
    (hc : s.Has c C₁) (hd : s.Has d C₂) :
    let res := s.push (.comp n d c)
    res.1.Valid ∧ res.1.Has res.2 (C₂.comp C₁) :=
  let hext := push_extends s (.comp n d c)
  push_of_realizes hV (by simp [DagNode.children, hd.lt_length, hc.lt_length])
    (Dag.realizes_comp (push_getElem?_self s _) hd.lt_length hc.lt_length
      (hext.has hd) (hext.has hc))
    ⟨hc.inputs_eq, by simp [hd.inputs_eq, hc.code, Circuit.code]⟩

/-- On a valid state, appending the append of nodes realizing `C₁` and `C₂` realizes
`C₁.append C₂` and keeps the state valid. -/
theorem push_append {s : DagState W S F} (hV : s.Valid) {n m p c d : ℕ}
    {C₁ : Circuit signature n m} {C₂ : Circuit signature n p}
    (hc : s.Has c C₁) (hd : s.Has d C₂) :
    let res := s.push (.append n c d)
    res.1.Valid ∧ res.1.Has res.2 (C₁.append C₂) :=
  let hext := push_extends s (.append n c d)
  push_of_realizes hV (by simp [DagNode.children, hc.lt_length, hd.lt_length])
    (Dag.realizes_append (push_getElem?_self s _) hc.lt_length hd.lt_length
      (hext.has hc) (hext.has hd))
    ⟨hc.inputs_eq, hd.inputs_eq⟩

/-- On a valid state, appending `k` copies of a node realizing `C` realizes `C.replicate k` and
keeps the state valid. -/
theorem push_replicate {s : DagState W S F} (hV : s.Valid) {n m c : ℕ} (k : ℕ)
    {C : Circuit signature n m} (hc : s.Has c C) :
    let res := s.push (.replicate n k c)
    res.1.Valid ∧ res.1.Has res.2 (C.replicate k) :=
  push_of_realizes hV (by simp [DagNode.children, hc.lt_length])
    (Dag.realizes_replicate (push_getElem?_self s _) hc.lt_length
      ((push_extends s _).has hc))
    hc.inputs_eq

/-- On a valid state, appending nodes realizing `A` and `B` side by side realizes `A.parallel B`
and keeps the state valid. -/
theorem push_parallel {s : DagState W S F} (hV : s.Valid) {n m p q a b : ℕ}
    {A : Circuit signature n m} {B : Circuit signature p q}
    (ha : s.Has a A) (hb : s.Has b B) :
    let res := s.push (.parallel n p a b)
    res.1.Valid ∧ res.1.Has res.2 (A.parallel B) :=
  let hext := push_extends s (.parallel n p a b)
  push_of_realizes hV (by simp [DagNode.children, ha.lt_length, hb.lt_length])
    (Dag.realizes_parallel (push_getElem?_self s _) ha.lt_length hb.lt_length
      (hext.has ha) (hext.has hb))
    ⟨ha.inputs_eq, hb.inputs_eq⟩

/-- On a valid state, appending a family node whose members have the codes of `cs` realizes
`Circuit.pi cs` and keeps the state valid. -/
theorem push_pi {s : DagState W S F} (hV : s.Valid) {n k : ℕ} (fam : F)
    (cs : Fin k → Circuit signature n 1)
    (hc : ∀ t : Fin k, DagCodeFamily.member fam t.val = (cs t).code) :
    let res := s.push (.pi n k fam)
    res.1.Valid ∧ res.1.Has res.2 (Circuit.pi cs) :=
  push_of_realizes hV (by simp [DagNode.children])
    (Dag.realizes_pi cs (push_getElem?_self s _) hc)
    fun t ht => hc ⟨t, ht⟩ ▸ codeBounded_circuit _

/-- On a valid state, appending a balanced node over nodes realizing `opC` and `unitC`, whose
members have the codes of `leaves`, realizes `Circuit.balanced opC unitC (List.ofFn leaves)` and
keeps the state valid. -/
theorem push_balanced {s : DagState W S F} (hV : s.Valid) {n r k op unit : ℕ} (fam : F)
    {opC : Circuit signature (r + r) r} {unitC : Circuit signature n r}
    (leaves : Fin k → Circuit signature n r)
    (hop : s.Has op opC) (hunit : s.Has unit unitC)
    (hc : ∀ t : Fin k, DagCodeFamily.member fam t.val = (leaves t).code) :
    let res := s.push (.balanced n op unit k fam)
    res.1.Valid ∧ res.1.Has res.2 (Circuit.balanced opC unitC (List.ofFn leaves)) :=
  let hext := push_extends s (.balanced n op unit k fam)
  push_of_realizes hV (by simp [DagNode.children, hop.lt_length, hunit.lt_length])
    (Dag.realizes_balanced leaves (push_getElem?_self s _) hop.lt_length hunit.lt_length
      (hext.has hop) (hext.has hunit) hc)
    ⟨hunit.inputs_eq, by simp [hop.inputs_eq, hop.code, Circuit.code], fun t ht => by
      rw [hc ⟨t, ht⟩, hop.code]; exact ⟨codeBounded_circuit _, by simp [Circuit.code]⟩⟩

/-- On a valid state with a node realizing `C` on `m` inputs, appending four nodes builds the
circuit on `m + n` inputs that applies `C` to the first `m` inputs and forwards the last `n`. The
new state extends the old one and stays valid. -/
theorem push_comp_castAdd_append_natAdd {s : DagState WireExpr S F} (hV : s.Valid)
    {m n p c : ℕ} {C : Circuit signature m p} (hc : s.Has c C) :
    let s₁ := s.push (.wire (m + n) m WireExpr.idE)
    let s₂ := s₁.1.push (.comp (m + n) c s₁.2)
    let s₃ := s₂.1.push (.wire (m + n) n (WireExpr.shiftE m))
    let res := s₃.1.push (.append (m + n) s₂.2 s₃.2)
    s.Extends res.1 ∧ res.1.Valid ∧
      res.1.Has res.2 ((C.comp (Circuit.wiring signature (Fin.castAdd n))).append
        (Circuit.wiring signature (Fin.natAdd m))) := by
  obtain ⟨e₁, v₁, hca⟩ := push_with_extension (push_wire_castAdd hV m n)
  obtain ⟨e₂, v₂, hleft⟩ := push_with_extension (push_comp v₁ hca (e₁.has hc))
  obtain ⟨e₃, v₃, hright⟩ := push_with_extension (push_wire_natAdd v₂ m n)
  obtain ⟨e₄, v₄, hres⟩ := push_with_extension (push_append v₃ (e₃.has hleft) hright)
  exact ⟨e₁.trans <| e₂.trans <| e₃.trans e₄, v₄, hres⟩

end DagState

end Cslib.Circuits.Boolean
