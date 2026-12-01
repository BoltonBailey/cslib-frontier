/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Computability.Circuit.DecomposableGates
public import CslibFrontier.Computability.Circuit.NNF.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation

/-!
# Deterministic decomposable circuits

A *deterministic decomposable circuit* (d-D) is a Boolean circuit with constants, inputs, and
AND, OR and NOT gates in which every AND is *decomposable*, its arguments reading disjoint sets of
inputs, and every OR is *deterministic*, at most one of its arguments being true on any input
[Monet and Olteanu, Definition 3][MonetOlteanu2018]. NOT gates may occur anywhere, not only at the
inputs as in a d-DNNF. Both conditions are pairwise over the arguments of a gate. Decomposability is
a syntactic condition on the inputs that can reach each argument
(`Cslib.Circuits.Program.IsDecomposableAt`); determinism is a semantic condition on the values.

Here the circuits are those of the De Morgan basis (`Cslib.Circuits.Boolean.signature`), with binary
AND and OR and also Boolean constants, and size counts gates (`Cslib.Circuits.Circuit.size`). An
unbounded fan-in AND or OR with `k` arguments is a binary tree of `k - 1` gates of the same kind,
which is decomposable or deterministic when the original gate is, so a d-D with unbounded fan-in and
`s` wires gives a binary one with at most `s` AND and OR gates, besides its NOT gates and constants.

**Positions, not predecessors.** Definition 3 compares the distinct predecessor gates of an AND or
OR. Here the conditions compare argument positions, and two positions of a gate can read the same
earlier line. Such a gate can fail the conditions even with one distinct predecessor: `x ∨ x` is not
deterministic at `x = true`, and `x ∧ x` is not decomposable, both arguments reading `{x}`. So the
definitions agree with Definition 3 for circuits whose ANDs and ORs have distinct predecessors,
which removing repeated arguments achieves (`x ∧ x` and `x ∨ x` are `x`). The positional form is the
one the arithmetic simulation of #8623 uses, where an AND becomes a product of its arguments.

The conditions are stated gate by gate on the lines of the program (`Cslib.Circuits.Program.lines`),
so they are decidable, and they split along the last gate
(`Cslib.Circuits.Program.isDecomposableAt_gate_iff`,
`Cslib.Circuits.Program.isDeterministic_gate_iff`).

**Embedding d-DNNFs (`NNF.toCircuit`).** Sorting the nodes of an `NNF (Fin n) N` by rank compiles
it into a De Morgan circuit `Circuit Boolean.signature n 1` with at most `C.size` gates (zero gates
for positive literals and one gate for each other node), preserving evaluation
(`NNF.eval_toCircuit`), decomposability (`NNF.isDecomposableAt_toCircuit`) and determinism
(`NNF.isDeterministic_toCircuit`). In particular, every d-DNNF is a d-D
(`NNF.isDeterministicDecomposable_toCircuit`). The converse fails:
`Circuit.IsDeterministicDecomposable` allows internal NOT gates (so negating any d-D costs one
gate), whereas `NNF` pushes negations to leaves, a gap witnessed per-graph for balanced-cut cubic
`3`-edge-coloured expanders in `CslibFrontier/Computability/Circuit/NNF/Negation/Separation.lean`
(`CubicEdgeColoring.ddnnf_negation_separation`, conditional exponential family step
`NNF.exponential_separation_of_expanders`, open unconditionally under #4668).

## Main definitions

* `Cslib.Circuits.Program.IsDeterministic`: every OR of a De Morgan program is deterministic.
* `Cslib.Circuits.Circuit.IsDeterministicDecomposable`: a d-D, a De Morgan circuit whose ANDs are
  decomposable (`Cslib.Circuits.Program.IsDecomposableAt`) and whose ORs are deterministic.
* `Cslib.Circuits.NNF.toCircuit`: compilation of an NNF DAG into a De Morgan circuit.

## Main results

* `Cslib.Circuits.Program.isDeterministic_gate_iff`: determinism of a program with one more gate.
* `Cslib.Circuits.NNF.eval_toCircuit`, `Cslib.Circuits.NNF.size_toCircuit_le`: evaluation and size
  of the compiled NNF circuit.
* `Cslib.Circuits.NNF.isDeterministicDecomposable_toCircuit`: every d-DNNF compiles to a d-D.

## References

* [M. Monet and D. Olteanu, *Towards Deterministic Decomposable Circuits for Safe
  Queries*][MonetOlteanu2018]
-/

public section

namespace Cslib.Circuits

variable {n g m : ℕ}

/-- Every OR of a De Morgan program is *deterministic*: no input makes two distinct arguments of it
true [Monet and Olteanu, Definition 3][MonetOlteanu2018]. -/
def Program.IsDeterministic (p : Program Boolean.signature n g) : Prop :=
  ∀ k, (p.lines k).op = .or → ∀ x : Fin n → Bool, Pairwise fun a b =>
    ¬(p.trace Boolean.interpretation x ((p.lines k).wires a) = true ∧
      p.trace Boolean.interpretation x ((p.lines k).wires b) = true)

instance (p : Program Boolean.signature n g) : Decidable p.IsDeterministic :=
  inferInstanceAs (Decidable (∀ k, (p.lines k).op = .or → ∀ x : Fin n → Bool, ∀ a b, a ≠ b →
    ¬(p.trace Boolean.interpretation x ((p.lines k).wires a) = true ∧
      p.trace Boolean.interpretation x ((p.lines k).wires b) = true)))

/-- The empty program is deterministic. -/
@[simp] theorem Program.isDeterministic_empty :
    (Program.empty : Program Boolean.signature n 0).IsDeterministic :=
  fun k => k.elim0

/-- A program with one more gate is deterministic when the earlier gates are and, if the new gate
is an OR, no input makes two distinct arguments of it true. -/
@[simp] theorem Program.isDeterministic_gate_iff (p : Program Boolean.signature n g)
    (line : Line Boolean.signature n g) :
    (p.gate line).IsDeterministic ↔ p.IsDeterministic ∧
      (line.op = .or → ∀ x : Fin n → Bool, Pairwise fun a b =>
        ¬(p.trace Boolean.interpretation x (line.wires a) = true ∧
          p.trace Boolean.interpretation x (line.wires b) = true)) := by
  unfold IsDeterministic
  rw [Fin.forall_fin_succ']
  refine and_congr (forall_congr' fun k => ?_) ?_
  · generalize hk : (p.gate line).lines k.castSucc = l
    rw [lines_gate_castSucc] at hk
    subst hk
    simp [Line.mapWires]
  · generalize hk : (p.gate line).lines (Fin.last g) = l
    rw [lines_gate_last] at hk
    subst hk
    simp [Line.mapWires]

/-- A *deterministic decomposable circuit* (d-D): a De Morgan circuit whose ANDs are decomposable
and whose ORs are deterministic, with NOT gates anywhere
[Monet and Olteanu, Definition 3][MonetOlteanu2018]. -/
structure Circuit.IsDeterministicDecomposable (c : Circuit Boolean.signature n m) : Prop where
  /-- Every AND is decomposable: its arguments are reached by disjoint sets of inputs. -/
  decomposable : c.program.IsDecomposableAt (· = .and)
  /-- Every OR is deterministic. -/
  deterministic : c.program.IsDeterministic

instance (c : Circuit Boolean.signature n m) : Decidable c.IsDeterministicDecomposable :=
  decidable_of_iff (c.program.IsDecomposableAt (· = .and) ∧ c.program.IsDeterministic)
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.decomposable, h.deterministic⟩⟩

/-! ### Compiling NNF circuits into De Morgan circuits -/

namespace NNF

/-- Prefix of a straight-line De Morgan program compiling the first `k` nodes in topological
order. -/
private structure Compiled (n k : ℕ) where
  size : ℕ
  program : Program Boolean.signature n size
  wire : Fin k → Wire n size

/-- Index of a lower-rank child in the prefix `0, …, k - 1` of a rank-monotone enumeration. -/
private def childIdx {N : Type*} {s k : ℕ} (C : NNF (Fin n) N) (topo : Fin s ≃ N)
    (hmono : Monotone (C.rank ∘ topo)) (hk : k < s) {u : N}
    (hlt : C.rank u < C.rank (topo ⟨k, hk⟩)) : Fin k :=
  ⟨(topo.symm u).val, by
    have hlt' : topo.symm u < ⟨k, hk⟩ :=
      lt_of_not_ge fun h =>
        not_le_of_gt hlt (by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hmono h)
    exact hlt'⟩

private theorem topo_childIdx {N : Type*} {s k : ℕ} (C : NNF (Fin n) N) (topo : Fin s ≃ N)
    (hmono : Monotone (C.rank ∘ topo)) (hk : k < s) {u : N}
    (hlt : C.rank u < C.rank (topo ⟨k, hk⟩)) :
    topo ⟨(childIdx C topo hmono hk hlt).val,
      lt_of_lt_of_le (childIdx C topo hmono hk hlt).isLt (Nat.le_of_lt hk)⟩ = u := by
  exact topo.apply_symm_apply u

/-- Compile the first `k` nodes of `C` in the rank-monotone order `topo`. -/
private def compileStep {N : Type*} {s : ℕ} (C : NNF (Fin n) N) (topo : Fin s ≃ N)
    (hmono : Monotone (C.rank ∘ topo)) : (k : ℕ) → k ≤ s → Compiled n k
  | 0, _ => ⟨0, .empty, Fin.elim0⟩
  | k + 1, hk =>
    let prev := compileStep C topo hmono k (Nat.le_of_succ_le hk)
    let v := topo ⟨k, hk⟩
    match hg : C.gate v with
    | .lit i true =>
      ⟨prev.size, prev.program, Fin.lastCases (.input i) prev.wire⟩
    | .lit i false =>
      ⟨prev.size + 1, prev.program.gate ⟨.not, ![.input i]⟩,
        Fin.lastCases (.gate (Fin.last prev.size)) (Wire.castSucc ∘ prev.wire)⟩
    | .const b =>
      ⟨prev.size + 1, prev.program.gate ⟨.const b, Fin.elim0⟩,
        Fin.lastCases (.gate (Fin.last prev.size)) (Wire.castSucc ∘ prev.wire)⟩
    | .and l r =>
      let wl := prev.wire (childIdx C topo hmono hk (C.and_lt v l r hg).1)
      let wr := prev.wire (childIdx C topo hmono hk (C.and_lt v l r hg).2)
      ⟨prev.size + 1, prev.program.gate ⟨.and, ![wl, wr]⟩,
        Fin.lastCases (.gate (Fin.last prev.size)) (Wire.castSucc ∘ prev.wire)⟩
    | .or l r =>
      let wl := prev.wire (childIdx C topo hmono hk (C.or_lt v l r hg).1)
      let wr := prev.wire (childIdx C topo hmono hk (C.or_lt v l r hg).2)
      ⟨prev.size + 1, prev.program.gate ⟨.or, ![wl, wr]⟩,
        Fin.lastCases (.gate (Fin.last prev.size)) (Wire.castSucc ∘ prev.wire)⟩

private theorem size_compileStep_le {N : Type*} {s : ℕ} (C : NNF (Fin n) N) (topo : Fin s ≃ N)
    (hmono : Monotone (C.rank ∘ topo)) :
    ∀ (k : ℕ) (hk : k ≤ s), (compileStep C topo hmono k hk).size ≤ k
  | 0, _ => le_rfl
  | k + 1, hk => by
    have ih := size_compileStep_le C topo hmono k (Nat.le_of_succ_le hk)
    simp only [compileStep]
    split <;> dsimp only <;> omega

private theorem trace_compileStep {N : Type*} {s : ℕ} (C : NNF (Fin n) N) (topo : Fin s ≃ N)
    (hmono : Monotone (C.rank ∘ topo)) :
    ∀ (k : ℕ) (hk : k ≤ s) (j : Fin k) (x : Fin n → Bool),
      (compileStep C topo hmono k hk).program.trace Boolean.interpretation x
        ((compileStep C topo hmono k hk).wire j) =
        C.eval x (topo ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)
  | 0, _, j, _ => j.elim0
  | k + 1, hk, j, x => by
    have ih := trace_compileStep C topo hmono k (Nat.le_of_succ_le hk)
    simp only [compileStep]
    split <;> rename_i hg <;> refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp only [Fin.lastCases_last, Program.trace_input, C.eval_lit hg, Fin.val_last,
        beq_true]
    · simpa only [Fin.lastCases_castSucc, Fin.val_castSucc] using ih j' x
    · simp only [Fin.lastCases_last, Program.trace_gateWire, Program.gateFunction_gate_last,
        Line.eval, Boolean.interpretation, Function.comp_apply, Matrix.cons_val_zero,
        C.eval_lit hg, Fin.val_last, beq_false]
      rfl
    · simp only [Fin.lastCases_castSucc, Function.comp_apply, Program.trace_gate_castSucc,
        Fin.val_castSucc]
      exact ih j' x
    · simp only [Fin.lastCases_last, Program.trace_gateWire, Program.gateFunction_gate_last,
        Line.eval, Boolean.interpretation, C.eval_const hg, Fin.val_last]
    · simp only [Fin.lastCases_castSucc, Function.comp_apply, Program.trace_gate_castSucc,
        Fin.val_castSucc]
      exact ih j' x
    · simp only [Fin.lastCases_last, Program.trace_gateWire, Program.gateFunction_gate_last,
        Line.eval, Boolean.interpretation, Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, C.eval_and hg, Fin.val_last]
      change ((compileStep C topo hmono k _).program.trace Boolean.interpretation x _ &&
        (compileStep C topo hmono k _).program.trace Boolean.interpretation x _) = _
      rw [ih, ih, topo_childIdx, topo_childIdx]
    · simp only [Fin.lastCases_castSucc, Function.comp_apply, Program.trace_gate_castSucc,
        Fin.val_castSucc]
      exact ih j' x
    · simp only [Fin.lastCases_last, Program.trace_gateWire, Program.gateFunction_gate_last,
        Line.eval, Boolean.interpretation, Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, C.eval_or hg, Fin.val_last]
      change ((compileStep C topo hmono k _).program.trace Boolean.interpretation x _ ||
        (compileStep C topo hmono k _).program.trace Boolean.interpretation x _) = _
      rw [ih, ih, topo_childIdx, topo_childIdx]
    · simp only [Fin.lastCases_castSucc, Function.comp_apply, Program.trace_gate_castSucc,
        Fin.val_castSucc]
      exact ih j' x

private theorem wireSupport_compileStep {N : Type*} {s : ℕ} (C : NNF (Fin n) N) (topo : Fin s ≃ N)
    (hmono : Monotone (C.rank ∘ topo)) :
    ∀ (k : ℕ) (hk : k ≤ s) (j : Fin k),
      (compileStep C topo hmono k hk).program.wireSupport
        ((compileStep C topo hmono k hk).wire j) =
        C.vars (topo ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)
  | 0, _, j => j.elim0
  | k + 1, hk, j => by
    have ih := wireSupport_compileStep C topo hmono k (Nat.le_of_succ_le hk)
    simp only [compileStep]
    split <;> rename_i hg <;> refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp only [Fin.lastCases_last, Program.wireSupport_input, C.vars_lit hg, Fin.val_last]
    · simpa only [Fin.lastCases_castSucc, Fin.val_castSucc] using ih j'
    · simp only [Fin.lastCases_last, Program.wireSupport_gate_last, C.vars_lit hg, Fin.val_last]
      ext a
      simp [Line.mem_inputSupport]
    · simp only [Fin.lastCases_castSucc, Function.comp_apply, Program.wireSupport_gate_castSucc,
        Fin.val_castSucc]
      exact ih j'
    · simp only [Fin.lastCases_last, Program.wireSupport_gate_last, C.vars_const hg, Fin.val_last]
      ext a
      simp [Line.mem_inputSupport]
    · simp only [Fin.lastCases_castSucc, Function.comp_apply, Program.wireSupport_gate_castSucc,
        Fin.val_castSucc]
      exact ih j'
    · simp only [Fin.lastCases_last, Program.wireSupport_gate_last, C.vars_and hg, Fin.val_last]
      ext a
      simp only [Line.mem_inputSupport, Fin.exists_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, ih, topo_childIdx, Finset.mem_union]
    · simp only [Fin.lastCases_castSucc, Function.comp_apply, Program.wireSupport_gate_castSucc,
        Fin.val_castSucc]
      exact ih j'
    · simp only [Fin.lastCases_last, Program.wireSupport_gate_last, C.vars_or hg, Fin.val_last]
      ext a
      simp only [Line.mem_inputSupport, Fin.exists_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, ih, topo_childIdx, Finset.mem_union]
    · simp only [Fin.lastCases_castSucc, Function.comp_apply, Program.wireSupport_gate_castSucc,
        Fin.val_castSucc]
      exact ih j'

private theorem isDecomposableAt_compileStep {N : Type*} {s : ℕ} (C : NNF (Fin n) N)
    (topo : Fin s ≃ N) (hmono : Monotone (C.rank ∘ topo)) (hC : C.IsDecomposable) :
    ∀ (k : ℕ) (hk : k ≤ s), (compileStep C topo hmono k hk).program.IsDecomposableAt (· = .and)
  | 0, _ => Program.isDecomposableAt_empty _
  | k + 1, hk => by
    have ih := isDecomposableAt_compileStep C topo hmono hC k (Nat.le_of_succ_le hk)
    simp only [compileStep]
    split
    · exact ih
    · simp [Program.isDecomposableAt_gate_iff, ih]
    · simp [Program.isDecomposableAt_gate_iff, ih]
    · rename_i l r hg
      rw [Program.isDecomposableAt_gate_iff]
      refine ⟨ih, fun _ a b hab => ?_⟩
      have hdisj := hC _ l r hg
      let prev := compileStep C topo hmono k (Nat.le_of_succ_le hk)
      let il := childIdx C topo hmono hk (C.and_lt _ l r hg).1
      let ir := childIdx C topo hmono hk (C.and_lt _ l r hg).2
      have hwl : prev.program.wireSupport (prev.wire il) = C.vars l := by
        rw [wireSupport_compileStep, topo_childIdx]
      have hwr : prev.program.wireSupport (prev.wire ir) = C.vars r := by
        rw [wireSupport_compileStep, topo_childIdx]
      match a, b with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hab
      | ⟨0, _⟩, ⟨1, _⟩ =>
        change Disjoint (prev.program.wireSupport (prev.wire il))
          (prev.program.wireSupport (prev.wire ir))
        rw [hwl, hwr]
        exact hdisj
      | ⟨1, _⟩, ⟨0, _⟩ =>
        change Disjoint (prev.program.wireSupport (prev.wire ir))
          (prev.program.wireSupport (prev.wire il))
        rw [hwl, hwr]
        exact hdisj.symm
    · simp [Program.isDecomposableAt_gate_iff, ih]

private theorem isDeterministic_compileStep {N : Type*} {s : ℕ} (C : NNF (Fin n) N)
    (topo : Fin s ≃ N) (hmono : Monotone (C.rank ∘ topo)) (hC : C.IsDeterministic) :
    ∀ (k : ℕ) (hk : k ≤ s), (compileStep C topo hmono k hk).program.IsDeterministic
  | 0, _ => Program.isDeterministic_empty
  | k + 1, hk => by
    have ih := isDeterministic_compileStep C topo hmono hC k (Nat.le_of_succ_le hk)
    simp only [compileStep]
    split
    · exact ih
    · simp [Program.isDeterministic_gate_iff, ih]
    · simp [Program.isDeterministic_gate_iff, ih]
    · simp [Program.isDeterministic_gate_iff, ih]
    · rename_i l r hg
      rw [Program.isDeterministic_gate_iff]
      refine ⟨ih, fun _ x a b hab => ?_⟩
      have hdet := hC _ l r hg x
      let prev := compileStep C topo hmono k (Nat.le_of_succ_le hk)
      let il := childIdx C topo hmono hk (C.or_lt _ l r hg).1
      let ir := childIdx C topo hmono hk (C.or_lt _ l r hg).2
      have htl : prev.program.trace Boolean.interpretation x (prev.wire il) = C.eval x l := by
        rw [trace_compileStep, topo_childIdx]
      have htr : prev.program.trace Boolean.interpretation x (prev.wire ir) = C.eval x r := by
        rw [trace_compileStep, topo_childIdx]
      match a, b with
      | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hab
      | ⟨0, _⟩, ⟨1, _⟩ =>
        change ¬(prev.program.trace Boolean.interpretation x (prev.wire il) = true ∧
          prev.program.trace Boolean.interpretation x (prev.wire ir) = true)
        rw [htl, htr]
        exact hdet
      | ⟨1, _⟩, ⟨0, _⟩ =>
        change ¬(prev.program.trace Boolean.interpretation x (prev.wire ir) = true ∧
          prev.program.trace Boolean.interpretation x (prev.wire il) = true)
        rw [htl, htr]
        exact fun ⟨hr, hl⟩ => hdet ⟨hl, hr⟩

/-- A topological ordering of the nodes of `C` by non-decreasing rank. -/
private noncomputable def topoOrder {N : Type*} [Fintype N] (C : NNF (Fin n) N) :
    Fin (Fintype.card N) ≃ N :=
  let e := Fintype.equivFin N
  (Tuple.sort (C.rank ∘ e.symm)).trans e.symm

private theorem monotone_topoOrder {N : Type*} [Fintype N] (C : NNF (Fin n) N) :
    Monotone (C.rank ∘ C.topoOrder) := by
  simpa only [topoOrder, Equiv.coe_trans, Function.comp_assoc] using
    Tuple.monotone_sort (C.rank ∘ (Fintype.equivFin N).symm)

/-- Compile an NNF circuit on `Fin n` into a De Morgan straight-line circuit
`Circuit Boolean.signature n 1`: positive literals reuse input wires directly and every other node
becomes one De Morgan gate. -/
noncomputable def toCircuit {N : Type*} [Fintype N] (C : NNF (Fin n) N) :
    Circuit Boolean.signature n 1 :=
  let comp := compileStep C C.topoOrder C.monotone_topoOrder (Fintype.card N) le_rfl
  ⟨comp.program, fun _ => comp.wire (C.topoOrder.symm C.root)⟩

/-- The compiled circuit has at most `C.size` gates (positive literals cost zero gates). -/
theorem size_toCircuit_le {N : Type*} [Fintype N] (C : NNF (Fin n) N) :
    C.toCircuit.size ≤ C.size :=
  size_compileStep_le C C.topoOrder C.monotone_topoOrder (Fintype.card N) le_rfl

/-- The compiled circuit computes the same Boolean function as `C`. -/
theorem eval_toCircuit {N : Type*} [Fintype N] (C : NNF (Fin n) N) (x : Fin n → Bool) :
    C.toCircuit.eval Boolean.interpretation x 0 = C.toFun x := by
  unfold toCircuit Circuit.eval
  dsimp only [Function.comp_apply]
  rw [trace_compileStep]
  exact congrArg (C.eval x) (C.topoOrder.apply_symm_apply C.root)

/-- Compiling a decomposable NNF produces a De Morgan program decomposable at AND gates. -/
theorem isDecomposableAt_toCircuit {N : Type*} [Fintype N] {C : NNF (Fin n) N}
    (hC : C.IsDecomposable) : C.toCircuit.program.IsDecomposableAt (· = .and) :=
  isDecomposableAt_compileStep C C.topoOrder C.monotone_topoOrder hC (Fintype.card N) le_rfl

/-- Compiling a deterministic NNF produces a deterministic De Morgan program. -/
theorem isDeterministic_toCircuit {N : Type*} [Fintype N] {C : NNF (Fin n) N}
    (hC : C.IsDeterministic) : C.toCircuit.program.IsDeterministic :=
  isDeterministic_compileStep C C.topoOrder C.monotone_topoOrder hC (Fintype.card N) le_rfl

/-- **Every d-DNNF compiles to a deterministic decomposable circuit (d-D)** of at most the same
size. The converse fails because `Circuit.IsDeterministicDecomposable` permits internal NOT gates,
whereas `NNF` restricts negations to leaves
(see `CslibFrontier/Computability/Circuit/NNF/Negation/Separation.lean`). -/
theorem isDeterministicDecomposable_toCircuit {N : Type*} [Fintype N] {C : NNF (Fin n) N}
    (hdec : C.IsDecomposable) (hdet : C.IsDeterministic) :
    C.toCircuit.IsDeterministicDecomposable :=
  ⟨isDecomposableAt_toCircuit hdec, isDeterministic_toCircuit hdet⟩

end NNF

end Cslib.Circuits
