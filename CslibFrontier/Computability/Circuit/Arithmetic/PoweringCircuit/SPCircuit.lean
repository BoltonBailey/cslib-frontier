/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.PoweringCircuit.Structure
public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit

/-!
# Exact bridge from `SPCircuit` to `PoweringCircuit`

Embeds any unbounded-fan-in `Cslib.Circuits.Arithmetic.SPCircuit K N` into a
`Cslib.Circuits.Arithmetic.PoweringCircuit K (Fin N)` on `N + C.size` nodes, preserving the formal
polynomial (`eval_ofSPCircuit`), exact product depth (`prodDepth_ofSPCircuit`), wire count
(`wireCount_ofSPCircuit`), `IsStandardSumProd`, `HasPosExponents`, and `IsSimple` transfer, while
bounding circuit depth and internal gate count.
-/

public section

namespace Cslib.Circuits.Arithmetic

namespace PoweringCircuit

universe u

/-- Map a wire of an `N`-input, `S`-gate circuit to its node index in `Fin (N + S)`: input `i`
maps to `Fin.castAdd S i`, and gate `g` maps to `Fin.natAdd N g`. -/
private abbrev spWireToNode {N S : ℕ} : Wire N S → Fin (N + S)
  | .input i => Fin.castAdd S i
  | .gate g => Fin.natAdd N g

private theorem spWireToNode_lt_of_line {K : Type u} {N S : ℕ}
    (p : Program (sigmaPiSignature K) N S) (g : Fin S)
    (a : Fin ((sigmaPiSignature K).Arity (p.lines g).op)) :
    (spWireToNode ((p.lines g).wires a)).val < N + g.val := by
  cases hw : (p.lines g).wires a with
  | input i => exact Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right N g.val)
  | gate j => exact Nat.add_lt_add_left (p.lt_of_lines_wires_eq_gate g a j hw) N

private theorem spWireToNode_injective {N S : ℕ} : Function.Injective (@spWireToNode N S) := by
  rintro (i₁ | g₁) (i₂ | g₂) h <;>
    have hv := congrArg Fin.val h <;>
    simp only [spWireToNode, Fin.val_castAdd, Fin.val_natAdd] at hv
  · exact congrArg Wire.input (Fin.ext hv)
  · omega
  · omega
  · exact congrArg Wire.gate (Fin.ext (by omega))

private def spLineToGate {K : Type u} [Zero K] [One K] {N S idx : ℕ}
    (op : SigmaPiOp K) (wires : Fin op.arity → Wire N S)
    (hlt : ∀ a, (spWireToNode (wires a)).val < idx) : PoweringGate K (Fin N) idx :=
  match op, wires, hlt with
  | .add m c, wires, hlt =>
    .sum 0 (List.ofFn fun a : Fin m => (⟨(spWireToNode (wires a)).val, hlt a⟩, c a))
  | .mul m, wires, hlt =>
    .prodPow 1 (List.ofFn fun a : Fin m => (⟨(spWireToNode (wires a)).val, hlt a⟩, 1))
  | .const a, _, _ => .const a

private theorem foldr_max_ofFn {m : ℕ} (f : Fin m → ℕ) :
    (List.ofFn f).foldr max 0 = Finset.univ.sup f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.ofFn_succ, List.foldr_cons, ih, Fin.univ_succ, Finset.sup_cons, Finset.sup_map]
    rfl

/-- Embed an unbounded-fan-in `SPCircuit K N` directly into a `PoweringCircuit K (Fin N)` with
`N + C.size` nodes: the first `N` nodes are the input variables and the remaining `C.size` nodes
are the program's gates. -/
def ofSPCircuit {K : Type u} [Zero K] [One K] {N : ℕ} (C : SPCircuit K N) :
    PoweringCircuit K (Fin N) where
  numNodes := N + C.size
  gates k :=
    if h : k.val < N then
      .var ⟨k.val, h⟩
    else
      have hsub : k.val - N < C.size := Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) k.isLt
      have hge : N + (k.val - N) = k.val := by omega
      spLineToGate (C.program.lines ⟨k.val - N, hsub⟩).op
        (C.program.lines ⟨k.val - N, hsub⟩).wires fun a =>
          Nat.lt_of_lt_of_eq (spWireToNode_lt_of_line C.program ⟨k.val - N, hsub⟩ a) hge
  output := spWireToNode (C.outputs 0)

private abbrev spNode {K : Type u} [Zero K] [One K] {N : ℕ} (C : SPCircuit K N)
    (w : Wire N C.size) : Fin (ofSPCircuit C).numNodes :=
  spWireToNode w

private theorem gates_ofSPCircuit_input {K : Type u} [Zero K] [One K] {N : ℕ} (C : SPCircuit K N)
    (i : Fin N) : (ofSPCircuit C).gates (spNode C (.input i)) = .var i := by
  simp only [ofSPCircuit, spNode, spWireToNode, Fin.val_castAdd, i.isLt, ↓reduceDIte, Fin.eta]

private theorem spLineToGate_congr {K : Type u} [Zero K] [One K] {N S idx : ℕ}
    (p : Program (sigmaPiSignature K) N S) {g₁ g₂ : Fin S} (h : g₁ = g₂)
    (h₁ : ∀ a, (spWireToNode ((p.lines g₁).wires a)).val < idx)
    (h₂ : ∀ a, (spWireToNode ((p.lines g₂).wires a)).val < idx) :
    spLineToGate (p.lines g₁).op (p.lines g₁).wires h₁ =
      spLineToGate (p.lines g₂).op (p.lines g₂).wires h₂ := by
  subst h
  rfl

private theorem gates_ofSPCircuit_gate {K : Type u} [Zero K] [One K] {N : ℕ} (C : SPCircuit K N)
    (g : Fin C.size) :
    (ofSPCircuit C).gates (spNode C (.gate g)) =
      spLineToGate (C.program.lines g).op (C.program.lines g).wires
        (spWireToNode_lt_of_line C.program g) := by
  have hnot : ¬ (N + g.val < N) := by omega
  simp only [ofSPCircuit, spNode, spWireToNode, Fin.val_natAdd, hnot, ↓reduceDIte]
  exact spLineToGate_congr C.program (Fin.ext (Nat.add_sub_cancel_left N g.val)) _ _

/-- Case-split on the compiled `PoweringGate` at gate node `g` of `ofSPCircuit C`. -/
private theorem spGate_cases {K : Type u} [Zero K] [One K] {N : ℕ} (C : SPCircuit K N)
    (g : Fin C.size) {P : Line (sigmaPiSignature K) N C.size → Prop}
    (hadd : ∀ (m : ℕ) (c : Fin m → K) (wires : Fin m → Wire N C.size)
      (hlt : ∀ a, (spWireToNode (wires a)).val < N + g.val),
      (ofSPCircuit C).gates (spNode C (.gate g)) =
        .sum 0 (List.ofFn fun a => (⟨(spWireToNode (wires a)).val, hlt a⟩, c a)) →
      P ⟨.add m c, wires⟩)
    (hmul : ∀ (m : ℕ) (wires : Fin m → Wire N C.size)
      (hlt : ∀ a, (spWireToNode (wires a)).val < N + g.val),
      (ofSPCircuit C).gates (spNode C (.gate g)) =
        .prodPow 1 (List.ofFn fun a => (⟨(spWireToNode (wires a)).val, hlt a⟩, 1)) →
      P ⟨.mul m, wires⟩)
    (hconst : ∀ (a : K) (wires : Fin 0 → Wire N C.size),
      (ofSPCircuit C).gates (spNode C (.gate g)) = .const a → P ⟨.const a, wires⟩) :
    P (C.program.lines g) := by
  have hg := gates_ofSPCircuit_gate C g
  generalize spWireToNode_lt_of_line C.program g = hlt at hg
  revert hg hlt
  rcases C.program.lines g with ⟨op, wires⟩
  cases op with
  | add m c => exact fun hlt hg => hadd m c wires hlt hg
  | mul m => exact fun hlt hg => hmul m wires hlt hg
  | const a => exact fun _ hg => hconst a wires hg

private theorem evalNode_ofSPCircuit_wire {K : Type u} [CommSemiring K] {N : ℕ}
    (C : SPCircuit K N) :
    ∀ w : Wire N C.size,
      (ofSPCircuit C).evalNode (spNode C w) =
        C.program.trace (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X w := by
  refine C.program.wire_induction (fun i => by
      rw [(ofSPCircuit C).evalNode_var (gates_ofSPCircuit_input C i), Program.trace_input])
    fun g ih => ?_
  rw [Program.trace_gate]
  refine spGate_cases C g (P := fun l =>
      (∀ a, (ofSPCircuit C).evalNode (spNode C (l.wires a)) =
        C.program.trace (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X (l.wires a)) →
      (ofSPCircuit C).evalNode (spNode C (.gate g)) =
        sigmaPiInterpretationWith K MvPolynomial.C l.op fun a =>
          C.program.trace (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X (l.wires a))
    ?_ ?_ ?_ ih
  · intro m c wires _ hg ih
    rw [(ofSPCircuit C).evalNode_sum hg, map_zero, zero_add, List.map_ofFn, List.sum_ofFn,
      sigmaPiInterpretationWith_add]
    exact Finset.sum_congr rfl fun a _ => congrArg (MvPolynomial.C (c a) * ·) (ih a)
  · intro m wires _ hg ih
    rw [(ofSPCircuit C).evalNode_prodPow hg, map_one, one_mul, List.map_ofFn, List.prod_ofFn,
      sigmaPiInterpretationWith_mul]
    exact Finset.prod_congr rfl fun a _ => (pow_one _).trans (ih a)
  · intro a _ hg _
    rw [(ofSPCircuit C).evalNode_const hg, sigmaPiInterpretationWith_const]

/-- Exact evaluation bridge: `ofSPCircuit C` computes the same formal polynomial as `C`. -/
@[simp] theorem eval_ofSPCircuit {K : Type u} [CommSemiring K] {N : ℕ} (C : SPCircuit K N) :
    (ofSPCircuit C).eval = C.polynomial :=
  (eval_eq _).trans (evalNode_ofSPCircuit_wire C (C.outputs 0))

variable {K : Type u} [Zero K] [One K] {N : ℕ}

@[simp] theorem numNodes_ofSPCircuit (C : SPCircuit K N) :
    (ofSPCircuit C).numNodes = N + C.size := by rfl

private theorem nodeProdDepth_ofSPCircuit_wire (C : SPCircuit K N) :
    ∀ w : Wire N C.size,
      (ofSPCircuit C).nodeProdDepth (spNode C w) =
        C.program.wireDepthsWith SigmaPiOp.mulCost w := by
  refine C.program.wire_induction (fun i => by
      rw [(ofSPCircuit C).nodeProdDepth_var (gates_ofSPCircuit_input C i),
        Program.wireDepthsWith_input])
    fun g ih => ?_
  rw [Program.wireDepthsWith_gateWire, Program.depthsWith_eq_depthWith_lines,
    Line.depthWith_eq_sup]
  refine spGate_cases C g (P := fun l =>
      (∀ a, (ofSPCircuit C).nodeProdDepth (spNode C (l.wires a)) =
        C.program.wireDepthsWith SigmaPiOp.mulCost (l.wires a)) →
      (ofSPCircuit C).nodeProdDepth (spNode C (.gate g)) =
        (Finset.univ.sup fun a => C.program.wireDepthsWith SigmaPiOp.mulCost (l.wires a)) +
          SigmaPiOp.mulCost l.op)
    ?_ ?_ ?_ ih
  · intro m c wires _ hg ih
    rw [(ofSPCircuit C).nodeProdDepth_sum hg, List.map_ofFn, foldr_max_ofFn,
      SigmaPiOp.mulCost_add, add_zero]
    exact Finset.sup_congr rfl fun a _ => ih a
  · intro m wires _ hg ih
    rw [(ofSPCircuit C).nodeProdDepth_prodPow hg, List.map_ofFn, foldr_max_ofFn,
      SigmaPiOp.mulCost_mul]
    exact congrArg (· + 1) (Finset.sup_congr rfl fun a _ => ih a)
  · intro a _ hg _
    simp [(ofSPCircuit C).nodeProdDepth_const hg]

/-- `ofSPCircuit C` has the exact same product depth as `C`. -/
@[simp] theorem prodDepth_ofSPCircuit (C : SPCircuit K N) :
    (ofSPCircuit C).prodDepth = C.productDepth := by
  rw [prodDepth_eq, SPCircuit.productDepth, Circuit.depthWith_eq_sup, Finset.univ_unique,
    Finset.sup_singleton]
  exact nodeProdDepth_ofSPCircuit_wire C (C.outputs 0)

private theorem nodeDepth_ofSPCircuit_wire_le (C : SPCircuit K N) :
    ∀ w : Wire N C.size, (ofSPCircuit C).nodeDepth (spNode C w) ≤ C.program.wireDepths w := by
  refine C.program.wire_induction
    (fun i => by simp [(ofSPCircuit C).nodeDepth_var (gates_ofSPCircuit_input C i)])
    fun g ih => ?_
  rw [← Program.wireDepthsWith_one, Program.wireDepthsWith_gateWire,
    Program.depthsWith_eq_depthWith_lines, Line.depthWith_eq_sup, Pi.one_apply,
    Program.wireDepthsWith_one]
  refine spGate_cases C g (P := fun l =>
      (∀ a, (ofSPCircuit C).nodeDepth (spNode C (l.wires a)) ≤ C.program.wireDepths (l.wires a)) →
      (ofSPCircuit C).nodeDepth (spNode C (.gate g)) ≤
        (Finset.univ.sup fun a => C.program.wireDepths (l.wires a)) + 1)
    ?_ ?_ ?_ ih
  · intro m c wires _ hg ih
    rw [(ofSPCircuit C).nodeDepth_sum hg, List.map_ofFn, foldr_max_ofFn]
    exact Nat.add_le_add_right (Finset.sup_mono_fun fun a _ => ih a) 1
  · intro m wires _ hg ih
    rw [(ofSPCircuit C).nodeDepth_prodPow hg, List.map_ofFn, foldr_max_ofFn]
    exact Nat.add_le_add_right (Finset.sup_mono_fun fun a _ => ih a) 1
  · intro a _ hg _
    simp [(ofSPCircuit C).nodeDepth_const hg]

/-- Circuit depth of `ofSPCircuit C` is at most the depth of `C`. -/
theorem depth_ofSPCircuit_le (C : SPCircuit K N) : (ofSPCircuit C).depth ≤ C.depth := by
  rw [depth_eq, ← Circuit.depthWith_one, Circuit.depthWith_eq_sup, Finset.univ_unique,
    Finset.sup_singleton]
  exact nodeDepth_ofSPCircuit_wire_le C (C.outputs 0)

/-- The internal gate count of `ofSPCircuit C` is at most `C.size` (the `N` variable nodes and any
constant leaves are not internal). -/
theorem internalGateCount_ofSPCircuit_le (C : SPCircuit K N) :
    (ofSPCircuit C).internalGateCount ≤ C.size := by
  rw [internalGateCount_eq, Finset.card_filter]
  change ∑ k : Fin (N + C.size), _ ≤ C.size
  rw [Fin.sum_univ_add,
    Finset.sum_eq_zero (fun i _ => by simp [gates_ofSPCircuit_input C i]), zero_add]
  exact (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => by split_ifs <;> decide).trans_eq (by simp)

/-- Total wire count of `ofSPCircuit C` equals the sum of arities of all gates in `C`. -/
theorem wireCount_ofSPCircuit (C : SPCircuit K N) :
    (ofSPCircuit C).wireCount =
      ∑ g : Fin C.size, (sigmaPiSignature K).Arity (C.program.lines g).op := by
  rw [wireCount_eq]
  change ∑ k : Fin (N + C.size), ((ofSPCircuit C).gates k).wireCount = _
  rw [Fin.sum_univ_add,
    Finset.sum_eq_zero (fun i _ => by rw [gates_ofSPCircuit_input C i, PoweringGate.wireCount_var]),
    zero_add]
  refine Finset.sum_congr rfl fun g _ => spGate_cases C g
    (P := fun l => ((ofSPCircuit C).gates (spNode C (.gate g))).wireCount = l.op.arity)
    (fun _ _ _ _ hg => by simp [hg])
    (fun _ _ _ hg => by simp [hg])
    (fun _ _ hg => by simp [hg])

/-- Every circuit obtained from `ofSPCircuit` is a standard sum-product circuit. -/
theorem isStandardSumProd_ofSPCircuit (C : SPCircuit K N) :
    (ofSPCircuit C).IsStandardSumProd := by
  rw [isStandardSumProd_iff]
  refine ⟨fun k => Fin.addCases (m := N) (n := C.size)
      (fun i _ _ hk => by cases (gates_ofSPCircuit_input C i).symm.trans hk)
      (fun g c _ hk => spGate_cases C g (P := fun _ => c = 0)
        (fun _ _ _ _ hg => ((PoweringGate.sum.injEq ..).mp (hg.symm.trans hk)).1.symm)
        (fun _ _ _ hg => by cases hg.symm.trans hk)
        (fun _ _ hg => by cases hg.symm.trans hk)) k,
    fun k => Fin.addCases (m := N) (n := C.size)
      (fun i _ _ hk => by cases (gates_ofSPCircuit_input C i).symm.trans hk)
      (fun g s ws hk => spGate_cases C g (P := fun _ => s = 1 ∧ ∀ p ∈ ws, p.snd = 1)
        (fun _ _ _ _ hg => by cases hg.symm.trans hk)
        (fun _ _ _ hg => by
          obtain ⟨rfl, rfl⟩ := (PoweringGate.prodPow.injEq ..).mp (hg.symm.trans hk)
          exact ⟨rfl, by simp⟩)
        (fun _ _ hg => by cases hg.symm.trans hk)) k⟩

/-- Every circuit obtained from `ofSPCircuit` has positive exponents. -/
theorem hasPosExponents_ofSPCircuit (C : SPCircuit K N) : (ofSPCircuit C).HasPosExponents :=
  (isStandardSumProd_ofSPCircuit C).hasPosExponents

/-- If `C : SPCircuit K N` is simple (`SPCircuit.IsSimple`), then every `.prodPow` gate of
`ofSPCircuit C` has pairwise distinct wire targets. -/
theorem prodPow_nodup_ofSPCircuit_of_isSimple {C : SPCircuit K N} (hC : C.IsSimple)
    (k : Fin (ofSPCircuit C).numNodes) (hpp : ((ofSPCircuit C).gates k).isProdPow = true) :
    ((ofSPCircuit C).gates k).wireTargets.Nodup := by
  revert hpp
  refine Fin.addCases (m := N) (n := C.size)
    (fun i hpp => by simp [gates_ofSPCircuit_input C i] at hpp)
    (fun g hpp => spGate_cases C g
      (P := fun l => (∀ m, l.op = .mul m → Function.Injective l.wires) →
        ((ofSPCircuit C).gates (spNode C (.gate g))).wireTargets.Nodup)
      (fun _ _ _ _ hg _ => by simp [hg] at hpp)
      (fun m wires _ hg hmul => by
        rw [hg, PoweringGate.wireTargets_prodPow, List.map_ofFn, List.nodup_ofFn]
        intro a b hab
        exact hmul m rfl (spWireToNode_injective (Fin.ext (by simpa using congrArg Fin.val hab))))
      (fun _ _ hg _ => by simp [hg] at hpp) (hC g)) k

end PoweringCircuit

end Cslib.Circuits.Arithmetic
