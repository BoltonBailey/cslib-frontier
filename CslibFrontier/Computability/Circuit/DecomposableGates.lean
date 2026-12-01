/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Composition
public import Cslib.Computability.Circuit.Simulation
import CslibFrontier.Computability.Circuit.Program

/-!
# Decomposable gates

The gates of a chosen kind in a straight-line program are *decomposable* when distinct arguments of
each of them are reached by disjoint sets of inputs (`Cslib.Circuits.Program.wireSupport`). This
is a syntactic condition on the program. For the AND gates of a Boolean circuit it is the
decomposability of d-DNNFs and of deterministic decomposable circuits
[Monet and Olteanu, Definition 3][MonetOlteanu2018], and for the multiplications of an arithmetic
circuit it is syntactic multilinearity.

The condition is stated gate by gate on the lines of the program (`Cslib.Circuits.Program.lines`),
so it is decidable, and it splits along the last gate
(`Cslib.Circuits.Program.isDecomposableAt_gate_iff`).

When a program `q` reads its inputs from wires with given supports `S`, as it does after being
appended to another program (`Cslib.Circuits.Program.append`), its decomposability is measured on
those supports (`Cslib.Circuits.Program.DecomposesOver`): the support of a wire of `q` is the
union of the supports `S i` of the inputs `i` reaching it
(`Cslib.Circuits.Program.wireSupport_append_appendedWire`). Replacing every gate by a circuit
(`Cslib.Circuits.Program.simulateProgram`) keeps the input supports of the original wires
(`Cslib.Circuits.Program.wireSupport_simulateRenaming`) and so keeps a program decomposable when
each replacement circuit decomposes over the supports of the arguments it is given
(`Cslib.Circuits.Program.isDecomposableAt_simulateProgram`).

When each input `i` carries a set `V i` of variables, the *scope* of a wire is the union of the sets
of the inputs reaching it (`Cslib.Circuits.Program.scope`). With pairwise disjoint sets, distinct
arguments of a decomposable gate have disjoint scopes
(`Cslib.Circuits.Program.IsDecomposableAt.disjoint_scope`).

## Main definitions

* `Cslib.Circuits.Program.IsDecomposableAt`: the gates of a given kind are decomposable.
* `Cslib.Circuits.Program.DecomposesOver`: the gates of a given kind are decomposable when the
  inputs have given supports.
* `Cslib.Circuits.Program.scope`: the variables of the inputs reaching a wire.

## Main results

* `Cslib.Circuits.Program.isDecomposableAt_gate_iff`: decomposability of a program with one more
  gate.
* `Cslib.Circuits.Program.isDecomposableAt_append_iff`: decomposability of a continued program.
* `Cslib.Circuits.Program.isDecomposableAt_simulateProgram`: replacing gates by decomposable
  circuits keeps a program decomposable.

## References

* [M. Monet and D. Olteanu, *Towards Deterministic Decomposable Circuits for Safe
  Queries*][MonetOlteanu2018]
-/

public section

namespace Cslib.Circuits

variable {σ : Signature} {n g : ℕ}

/-- The gates of `p` whose operation satisfies `product` are *decomposable*: distinct arguments of
each of them are reached by disjoint sets of inputs (`Program.wireSupport`). For Boolean AND gates
this is the decomposability of d-DNNFs and d-Ds, and for multiplications of arithmetic circuits it
is syntactic multilinearity. -/
def Program.IsDecomposableAt (p : Program σ n g) (product : σ.Op → Prop) : Prop :=
  ∀ k, product (p.lines k).op →
    Pairwise fun a b => Disjoint (p.wireSupport ((p.lines k).wires a))
      (p.wireSupport ((p.lines k).wires b))

instance (p : Program σ n g) (product : σ.Op → Prop) [DecidablePred product] :
    Decidable (p.IsDecomposableAt product) :=
  inferInstanceAs (Decidable (∀ k, product (p.lines k).op → ∀ a b, a ≠ b →
    Disjoint (p.wireSupport ((p.lines k).wires a)) (p.wireSupport ((p.lines k).wires b))))

/-- The empty program is decomposable. -/
@[simp] theorem Program.isDecomposableAt_empty (product : σ.Op → Prop) :
    (Program.empty : Program σ n 0).IsDecomposableAt product :=
  fun k => k.elim0

/-- Distinct arguments of a decomposable gate are reached by disjoint sets of inputs. -/
theorem Program.IsDecomposableAt.disjoint {p : Program σ n g} {product : σ.Op → Prop}
    (hp : p.IsDecomposableAt product) {k : Fin g} (hk : product (p.lines k).op)
    {a b : Fin (σ.Arity (p.lines k).op)} (hab : a ≠ b) :
    Disjoint (p.wireSupport ((p.lines k).wires a)) (p.wireSupport ((p.lines k).wires b)) :=
  hp k hk hab


/-! ### Scopes -/

section Scope

variable {τ : Type*} [DecidableEq τ] (V : Fin n → Finset τ) (p : Program σ n g)

/-- The *scope* of a wire when each input `i` carries the variables `V i`: the variables of the
inputs reaching it. -/
@[expose] def Program.scope (w : Wire n g) : Finset τ :=
  (p.wireSupport w).biUnion V

/-- The scope of an input is its set of variables. -/
@[simp] theorem Program.scope_input (i : Fin n) : p.scope V (Wire.input i) = V i := by
  simp [Program.scope]

/-- Scopes are kept when a gate is appended. -/
@[simp] theorem Program.scope_gate_castSucc (line : Line σ n g) (w : Wire n g) :
    (p.gate line).scope V w.castSucc = p.scope V w := by
  simp [Program.scope]

/-- The scope of the last gate is the union of the scopes of its arguments. -/
theorem Program.scope_gate_last (line : Line σ n g) :
    (p.gate line).scope V (Wire.gate (Fin.last g)) =
      Finset.univ.biUnion fun a => p.scope V (line.wires a) := by
  ext j
  simp [Program.scope, Line.inputSupport]
  tauto

/-- The scope of a gate is the union of the scopes of the wires it reads. -/
theorem Program.scope_gate (k : Fin g) :
    p.scope V (Wire.gate k) = Finset.univ.biUnion fun s => p.scope V ((p.lines k).wires s) := by
  have h : p.wireSupport (Wire.gate k) =
      Finset.univ.biUnion fun s => p.wireSupport ((p.lines k).wires s) :=
    p.trace_gate (supportInterpretation _ n) (fun i => {i}) k
  rw [Program.scope, h, Finset.biUnion_biUnion]
  rfl

/-- The scope of a wire read by a gate lies in the scope of the gate. -/
theorem Program.scope_wires_subset (k : Fin g) (s : Fin (σ.Arity (p.lines k).op)) :
    p.scope V ((p.lines k).wires s) ⊆ p.scope V (Wire.gate k) := by
  rw [Program.scope_gate]
  exact Finset.subset_biUnion_of_mem (fun s => p.scope V ((p.lines k).wires s))
    (Finset.mem_univ s)

variable {V p}

/-- Wires reached by disjoint sets of inputs have disjoint scopes, when the inputs carry pairwise
disjoint sets of variables. -/
theorem Program.disjoint_scope (hV : Pairwise fun i j => Disjoint (V i) (V j)) {u v : Wire n g}
    (h : Disjoint (p.wireSupport u) (p.wireSupport v)) : Disjoint (p.scope V u) (p.scope V v) := by
  rw [Program.scope, Program.scope, Finset.disjoint_biUnion_left]
  intro i hi
  rw [Finset.disjoint_biUnion_right]
  intro j hj
  exact hV fun hij => Finset.disjoint_left.mp h hi (hij ▸ hj)

/-- Distinct arguments of a decomposable gate have disjoint scopes, when the inputs carry pairwise
disjoint sets of variables. -/
theorem Program.IsDecomposableAt.disjoint_scope {product : σ.Op → Prop}
    (hp : p.IsDecomposableAt product) (hV : Pairwise fun i j => Disjoint (V i) (V j)) {k : Fin g}
    (hk : product (p.lines k).op) {a b : Fin (σ.Arity (p.lines k).op)} (hab : a ≠ b) :
    Disjoint (p.scope V ((p.lines k).wires a)) (p.scope V ((p.lines k).wires b)) :=
  Program.disjoint_scope hV (hp.disjoint hk hab)

end Scope

/-! ### Programs reading inputs with given supports -/

section Over

variable {k m : ℕ}

/-- The gates of `q` whose operation satisfies `product` are decomposable when each input `i` of
`q` has the support `S i`: distinct arguments of each of them are reached by disjoint unions of
input supports. With singleton supports this is `Program.IsDecomposableAt`. -/
def Program.DecomposesOver (q : Program σ k g) (product : σ.Op → Prop)
    (S : Fin k → Finset (Fin n)) : Prop :=
  ∀ j, product (q.lines j).op →
    Pairwise fun a b => Disjoint ((q.wireSupport ((q.lines j).wires a)).biUnion S)
      ((q.wireSupport ((q.lines j).wires b)).biUnion S)

/-- The empty program decomposes over any supports. -/
@[simp] theorem Program.decomposesOver_empty (product : σ.Op → Prop)
    (S : Fin k → Finset (Fin n)) : (Program.empty : Program σ k 0).DecomposesOver product S :=
  fun j => j.elim0

/-- A program with one more gate decomposes over `S` when the earlier gates do and, if the new gate
is of the given kind, its distinct arguments are reached by disjoint unions of input supports. -/
@[simp] theorem Program.decomposesOver_gate_iff (q : Program σ k g) (line : Line σ k g)
    (product : σ.Op → Prop) (S : Fin k → Finset (Fin n)) :
    (q.gate line).DecomposesOver product S ↔ q.DecomposesOver product S ∧
      (product line.op → Pairwise fun a b =>
        Disjoint ((q.wireSupport (line.wires a)).biUnion S)
          ((q.wireSupport (line.wires b)).biUnion S)) := by
  unfold DecomposesOver
  rw [Fin.forall_fin_succ']
  refine and_congr (forall_congr' fun j => ?_) ?_
  · generalize hj : (q.gate line).lines j.castSucc = l
    rw [lines_gate_castSucc] at hj
    subst hj
    simp [Line.mapWires]
  · generalize hj : (q.gate line).lines (Fin.last g) = l
    rw [lines_gate_last] at hj
    subst hj
    simp [Line.mapWires]

/-- Decomposability is decomposability over the singleton supports `{i}` of the inputs. -/
theorem Program.isDecomposableAt_iff_decomposesOver (p : Program σ n g)
    (product : σ.Op → Prop) :
    p.IsDecomposableAt product ↔ p.DecomposesOver product fun i => {i} := by
  simp [IsDecomposableAt, DecomposesOver]

/-- A program with one more gate is decomposable when the earlier gates are and, if the new gate
is of the given kind, its distinct arguments are reached by disjoint sets of inputs. -/
@[simp] theorem Program.isDecomposableAt_gate_iff (p : Program σ n g) (line : Line σ n g)
    (product : σ.Op → Prop) :
    (p.gate line).IsDecomposableAt product ↔ p.IsDecomposableAt product ∧
      (product line.op → Pairwise fun a b =>
        Disjoint (p.wireSupport (line.wires a)) (p.wireSupport (line.wires b))) := by
  unfold IsDecomposableAt
  rw [Fin.forall_fin_succ']
  refine and_congr (forall_congr' fun k => ?_) ?_
  · rw [lines_gate_castSucc]
    simp [Line.mapWires]
  · rw [lines_gate_last]
    simp [Line.mapWires]

/-- The support interpretation of a program run on any input supports `S` unions the supports of
the inputs reaching each wire. -/
theorem Program.trace_supportInterpretation (q : Program σ k g) (S : Fin k → Finset (Fin n))
    (w : Wire k g) : q.trace (supportInterpretation σ n) S w = (q.wireSupport w).biUnion S := by
  let h : Homomorphism (supportInterpretation σ k) (supportInterpretation σ n) :=
    ⟨fun A => A.biUnion S, fun op args => by
      ext i
      simp only [supportInterpretation, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Function.comp_apply]
      exact ⟨fun ⟨a, ⟨b, hb⟩, hi⟩ => ⟨b, a, hb, hi⟩, fun ⟨b, a, hb, hi⟩ => ⟨a, ⟨b, hb⟩, hi⟩⟩⟩
  have := congrFun (q.map_trace h fun i => {i}) w
  simpa [h, Function.comp_def, Program.wireSupport] using this.symm

/-- The wires of `p` keep their supports after `p` is continued. -/
@[simp] theorem Program.wireSupport_append_castAdd (p : Program σ n g) (feed : Fin k → Wire n g)
    (q : Program σ k m) (w : Wire n g) :
    (p.append feed q).wireSupport (w.castAdd m) = p.wireSupport w :=
  trace_append_castAdd p feed _ _ q w

/-- A wire of `q`, continuing `p`, is reached by the inputs reaching the wires of `p` that feed the
inputs of `q` reaching it. -/
theorem Program.wireSupport_append_appendedWire (p : Program σ n g) (feed : Fin k → Wire n g)
    (q : Program σ k m) (w : Wire k m) :
    (p.append feed q).wireSupport (appendedWire feed w) =
      (q.wireSupport w).biUnion fun i => p.wireSupport (feed i) :=
  (trace_append_appendedWire p feed _ _ q w).trans (q.trace_supportInterpretation _ w)

/-- **Decomposability of a continued program.** Continuing `p` by `q` gives a decomposable program
exactly when `p` is decomposable and `q` decomposes over the supports of the wires feeding it. -/
theorem Program.isDecomposableAt_append_iff (p : Program σ n g) (feed : Fin k → Wire n g)
    (q : Program σ k m) (product : σ.Op → Prop) :
    (p.append feed q).IsDecomposableAt product ↔
      p.IsDecomposableAt product ∧ q.DecomposesOver product fun i => p.wireSupport (feed i) := by
  induction q with
  | empty => simp [append]
  | gate q line ih =>
    rw [append, isDecomposableAt_gate_iff, ih, decomposesOver_gate_iff, and_assoc]
    simp [Line.mapWires, wireSupport_append_appendedWire]

end Over

/-! ### Simulation -/

section Simulation

universe w

variable {τ : Signature.{w}}

/-- Replacing every gate by a circuit whose output is reached by all its inputs keeps the support
of every original wire. -/
theorem Program.wireSupport_simulateRenaming (p : Program σ n g)
    (impl : ∀ op : σ.Op, Circuit τ (σ.Arity op) 1)
    (h : ∀ op, (impl op).program.wireSupport ((impl op).outputs 0) = Finset.univ) (w : Wire n g) :
    (p.simulateProgram impl).wireSupport (p.simulateRenaming impl w) = p.wireSupport w := by
  refine congrFun (p.trace_simulate impl (I := supportInterpretation σ n)
    (J := supportInterpretation τ n) (fun op S => funext fun j => ?_) fun i => {i}) w
  rw [Subsingleton.elim j 0]
  exact ((impl op).program.trace_supportInterpretation S _).trans (by rw [h]; rfl)

/-- **Simulation keeps programs decomposable.** Replace every gate of a program decomposable at
`product` by a circuit whose output is reached by all its inputs. If each replacement circuit
decomposes at `product'` over any supports of its arguments, pairwise disjoint when the replaced
gate is of kind `product`, then the simulated program is decomposable at `product'`. -/
theorem Program.isDecomposableAt_simulateProgram (p : Program σ n g)
    (impl : ∀ op : σ.Op, Circuit τ (σ.Arity op) 1) {product : σ.Op → Prop}
    {product' : τ.Op → Prop}
    (hsupport : ∀ op, (impl op).program.wireSupport ((impl op).outputs 0) = Finset.univ)
    (himpl : ∀ op (S : Fin (σ.Arity op) → Finset (Fin n)),
      (product op → Pairwise fun a b => Disjoint (S a) (S b)) →
        (impl op).program.DecomposesOver product' S)
    (hp : p.IsDecomposableAt product) : (p.simulateProgram impl).IsDecomposableAt product' := by
  induction p with
  | empty => exact isDecomposableAt_empty product'
  | gate q line ih =>
    rw [isDecomposableAt_gate_iff] at hp
    change ((q.simulateProgram impl).append _ (impl line.op).program).IsDecomposableAt product'
    rw [isDecomposableAt_append_iff]
    refine ⟨ih hp.1, himpl line.op _ fun hop a b hab => ?_⟩
    simp only [Function.comp_apply, wireSupport_simulateRenaming q impl hsupport]
    exact hp.2 hop hab

end Simulation

/-- A gate without arguments, such as a constant, is reached by no input. -/
theorem Program.wireSupport_gate_last_of_arity_eq_zero (p : Program σ n g) (line : Line σ n g)
    (h : σ.Arity line.op = 0) : (p.gate line).wireSupport (Wire.gate (Fin.last g)) = ∅ := by
  rw [Program.wireSupport_gate_last]
  ext i
  simp only [Line.mem_inputSupport, Finset.notMem_empty, iff_false, not_exists]
  intro a
  exact (Fin.cast h a).elim0

end Cslib.Circuits
