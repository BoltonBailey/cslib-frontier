/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.ReadOnceParity
public import CslibFrontier.Computability.Circuit.Arithmetic.SyntacticMultilinear
public import CslibFrontier.Computability.BranchingProgram.LabelledArithmetic
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Data.Fin.VecNotation
import CslibFrontier.Foundations.Data.List.Filter

/-!
# Arithmetizing read-once parity branching programs

Over a commutative ring, a contact testing `x i = true` becomes the variable `X i`, a contact
testing `x i = false` becomes `1 - X i`, and a rectifier becomes `1`. Summing over the paths from a
node to the target the products of these *literals* gives, at a point of the Boolean cube, the
number of paths that the point switches on [Volk, Section 2][Volk2026].

`Cslib.BranchingPrograms.NBP.toArith` computes these sums node by node with the arithmetic circuit
(`Cslib.BranchingPrograms.LabelledBP.toArith`) of the labelled branching program of `P`, in which
each wire is an edge labelled by its test: the value of a node is, starting from a `0` shared by
all nodes, the sum over its wires of the literal of the wire times the value of its head. A wire is
*kept* when some path leads from its head to the target and the coordinate it tests is tested on no
such path. Dropping the other wires makes the circuit syntactically multilinear
(`Cslib.BranchingPrograms.NBP.isSyntacticallyMultilinear_toArith`), and drops nothing that matters
in a read-once program: there the source computes the number of paths an input switches on
(`Cslib.BranchingPrograms.NBP.eval_toArith_bitPoint`). So the circuit computes the multilinear
extension of the path count (`Cslib.BranchingPrograms.NBP.eval_toArith_X`). It has two gates for
the constants `0` and `1` and at most five for each wire
(`Cslib.BranchingPrograms.NBP.size_toArith_le`), so its size is linear in the number of wires,
whatever the number of nodes.

Over `F₂`, the proof of Volk's Claim 2.6 replaces each `¬ x i` by `1 + x i`, turning a read-once
parity program into a syntactically multilinear algebraic branching program with the same edges,
and his Claim 2.2 turns a syntactically multilinear algebraic branching program of size `S` into a
syntactically multilinear circuit of size `O(S)` [Volk, Section 2][Volk2026]. `toArith` builds the
circuit directly, combining the two steps.

## Main definitions

* `Cslib.BranchingPrograms.NBP.toArith`: the arithmetic circuit of a branching program.

## Main results

* `Cslib.BranchingPrograms.NBP.size_toArith_le`: its size.
* `Cslib.BranchingPrograms.NBP.isSyntacticallyMultilinear_toArith`: it is syntactically
  multilinear.
* `Cslib.BranchingPrograms.NBP.eval_toArith_bitPoint`: for a read-once program it counts the
  switched-on paths at the Boolean points.
* `Cslib.BranchingPrograms.NBP.eval_toArith_X`: it computes the multilinear extension of the path
  count.
* `Cslib.BranchingPrograms.NBP.exists_syntacticallyMultilinear`: in characteristic two,
  syntactically multilinear circuits simulate read-once parity programs.

## References

* [B. L. Volk, *A Lower Bound for Read-Once Parity Branching Programs*][Volk2026]
-/

public section

namespace Cslib.BranchingPrograms

namespace NBP

open Cslib.Circuits MvPolynomial BitString
open Cslib.Circuits.TermSums (varIn accIn headIn)

universe u

variable {N : ℕ}

/-! ### The labelled program -/

section Labelled

variable {ι α : Type*}

/-- The labelled branching program of a program: each wire becomes an edge to its head, labelled by
its test. -/
private def toLabelled : {n : ℕ} → NBP ι α n → LabelledBP (Option (ι × α)) n
  | _, target => .target
  | _, node P wires => .node P.toLabelled (wires.map fun w => (w.label, w.head))

/-- The labelled program has an edge for each wire. -/
private theorem edgeCount_toLabelled :
    ∀ {n : ℕ} (P : NBP ι α n), P.toLabelled.edgeCount = P.wireCount
  | _, target => rfl
  | _, node P wires => by
    simp [toLabelled, LabelledBP.edgeCount, wireCount, edgeCount_toLabelled P]

/-- The labelled program tests the coordinates of the tests of the program. -/
private theorem tests_toLabelled : ∀ {n : ℕ} (P : NBP ι α n) (v : Fin n),
    P.toLabelled.tests (Option.map Prod.fst) v = (P.tests v).map (List.map Prod.fst)
  | _, target, v => by simp [toLabelled, tests]
  | _, node P wires, v => by
    induction v using Fin.lastCases with
    | last =>
      rw [toLabelled, LabelledBP.tests_node_last, tests_node_last, List.flatMap_map,
        List.map_flatMap]
      congr 1
      funext w
      rw [tests_toLabelled P w.head, List.map_map, List.map_map]
      congr 1
      funext l
      rcases w.label with _ | ⟨i, a⟩ <;> simp
    | cast v =>
      rw [toLabelled, LabelledBP.tests_node_castSucc, tests_node_castSucc]
      exact tests_toLabelled P v

/-- A program is read-once exactly when its labelled program is. -/
private theorem isReadOnce_iff_toLabelled {n : ℕ} {P : NBP ι α n} :
    P.IsReadOnce ↔ P.toLabelled.IsReadOnce (Option.map Prod.fst) := by
  have h : P.toLabelled.routes (Option.map Prod.fst) = P.routes.map (List.map Prod.fst) := by
    cases P with
    | target => rfl
    | node P wires =>
      rw [LabelledBP.routes, show (node P wires).toLabelled.source = Fin.last _ from rfl,
        tests_toLabelled, ← routes_node]
  simp [IsReadOnce, LabelledBP.IsReadOnce, h]

end Labelled

/-! ### Literals and term circuits -/

/-- The literal of a wire at the point `x`: `1` for a rectifier, `x i` for a contact testing
`x i = true`, and `1 - x i` for a contact testing `x i = false`. -/
private def litValue {A : Type*} [CommRing A] (x : Fin N → A) : Option (Fin N × Bool) → A
  | none => 1
  | some (i, true) => x i
  | some (i, false) => 1 - x i

/-- At a Boolean point the literal of a wire is `1` when the point switches the wire on, and `0`
otherwise. -/
private theorem litValue_bitPoint {A : Type*} [CommRing A] {n : ℕ} (x : Fin N → Bool)
    (w : Wire (Fin N) Bool n) : litValue (bitPoint x : Fin N → A) w.label = bitVal A (w.on x) := by
  obtain ⟨_, _ | ⟨i, b⟩⟩ := w
  · simp [litValue, Wire.on, bitVal]
  · cases b <;> cases hx : x i <;> simp [litValue, Wire.on, bitVal, hx]

variable (R : Type u) [CommRing R]

/-- The gates adding to the sum so far the literal of a wire times the value of its head: one
addition for a rectifier, a multiplication and an addition for a positive contact, and five gates
computing `acc + (head + (-1) * (x i * head))` for a negative contact. -/
private def termCircuit : Option (Fin N × Bool) → Circuit (arithSignature R) (N + 2) 1
  | none => ⟨(Program.empty : Program (arithSignature R) (N + 2) 0).gate
      ⟨ArithOp.add, ![Wire.input accIn, Wire.input headIn]⟩, fun _ => Wire.gate 0⟩
  | some (i, true) => ⟨((Program.empty : Program (arithSignature R) (N + 2) 0).gate
      ⟨ArithOp.mul, ![Wire.input (varIn i), Wire.input headIn]⟩).gate
      ⟨ArithOp.add, ![Wire.input accIn, Wire.gate 0]⟩, fun _ => Wire.gate 1⟩
  | some (i, false) => ⟨(((((Program.empty : Program (arithSignature R) (N + 2) 0).gate
      ⟨ArithOp.mul, ![Wire.input (varIn i), Wire.input headIn]⟩).gate
      ⟨ArithOp.const (-1), Fin.elim0⟩).gate ⟨ArithOp.mul, ![Wire.gate 1, Wire.gate 0]⟩).gate
      ⟨ArithOp.add, ![Wire.input headIn, Wire.gate 2]⟩).gate
      ⟨ArithOp.add, ![Wire.input accIn, Wire.gate 3]⟩, fun _ => Wire.gate 4⟩

/-- A term circuit has at most five gates. -/
private theorem size_termCircuit_le (l : Option (Fin N × Bool)) : (termCircuit R l).size ≤ 5 := by
  rcases l with _ | ⟨i, _ | _⟩ <;> simp [termCircuit]

/-- A term circuit adds the literal times the head to the sum, in every `R`-algebra. -/
private theorem eval_termCircuit (A : Type*) [CommRing A] [Algebra R A] (l : Option (Fin N × Bool))
    (y : Fin (N + 2) → A) :
    (termCircuit R l).eval (arithInterpretationWith R (algebraMap R A)) y 0 =
      y accIn + litValue (fun i => y (varIn i)) l * y headIn := by
  rcases l with _ | ⟨i, _ | _⟩
  · change y accIn + y headIn = _
    simp [litValue]
  · change y accIn + (y headIn + algebraMap R A (-1) * (y (varIn i) * y headIn)) = _
    simp only [litValue, map_neg, map_one]
    ring
  · change y accIn + y (varIn i) * y headIn = _
    rfl

/-- The output of a term circuit is reached by the sum so far, the head, and the variable tested
by the wire. -/
private theorem wireSupport_termCircuit_subset (l : Option (Fin N × Bool)) :
    (termCircuit R l).program.wireSupport ((termCircuit R l).outputs 0) ⊆
      {accIn, headIn} ∪ (l.map Prod.fst).toFinset.image varIn := by
  rcases l with _ | ⟨i, _ | _⟩
  · change Finset.univ.biUnion ![{accIn}, {headIn}] ⊆ _
    intro j
    simp [Fin.exists_fin_two]
  · change Finset.univ.biUnion ![{accIn}, Finset.univ.biUnion ![{headIn},
      Finset.univ.biUnion ![Finset.univ.biUnion (Fin.elim0 : Fin 0 → Finset (Fin (N + 2))),
        Finset.univ.biUnion ![{varIn i}, {headIn}]]]] ⊆ _
    intro j
    simp [Fin.exists_fin_two]
    tauto
  · change Finset.univ.biUnion ![{accIn}, Finset.univ.biUnion ![{varIn i}, {headIn}]] ⊆ _
    intro j
    simp [Fin.exists_fin_two]
    tauto

/-- The multiplications of a term circuit are decomposable when the variable tested by the wire does
not reach the head. -/
private theorem decomposesOver_termCircuit {n' : ℕ} (l : Option (Fin N × Bool))
    (S : Fin (N + 2) → Finset (Fin n'))
    (hS : ∀ i ∈ l.map Prod.fst, Disjoint (S (varIn i)) (S headIn)) :
    (termCircuit R l).program.DecomposesOver (· = .mul) S := by
  rcases l with _ | ⟨i, _ | _⟩
  · simp [termCircuit]
  · have h1 : (((Program.empty : Program (arithSignature R) (N + 2) 0).gate
        ⟨ArithOp.mul, ![Wire.input (varIn i), Wire.input headIn]⟩).gate
        ⟨ArithOp.const (-1), Fin.elim0⟩).wireSupport (Wire.gate 1) = ∅ := by
      exact Program.wireSupport_gate_last_of_arity_eq_zero _ _ rfl
    have hi := hS i rfl
    simp [termCircuit, Program.decomposesOver_gate_iff, Pairwise, Fin.forall_fin_two, h1, hi,
      hi.symm]
  · have hi := hS i rfl
    simp [termCircuit, Program.decomposesOver_gate_iff, Pairwise, Fin.forall_fin_two, hi, hi.symm]

/-! ### The circuit of a branching program -/

/-- The term gadget of the wire labels: the term circuits of the literals, which test the
coordinates of the contacts. -/
private def gadget : LabelledBP.TermGadget R N (Option (Fin N × Bool)) where
  term := termCircuit R
  var := Option.map Prod.fst
  size := 5
  size_le := size_termCircuit_le R
  wireSupport_subset := wireSupport_termCircuit_subset R
  decomposesOver := fun l _ S hS => decomposesOver_termCircuit R l S hS

variable {n : ℕ}

/-- The arithmetic circuit of a branching program: the circuit of its labelled branching program,
each wire an edge labelled by its test, with the term circuits of the literals. -/
def toArith (P : NBP (Fin N) Bool n) : Circuit (arithSignature R) N 1 :=
  LabelledBP.toArith (gadget R) P.toLabelled

variable {R}

/-- The path sums of the labelled program with the literals at a Boolean point are the numbers of
paths that the point switches on. -/
private theorem sums_toLabelled_bitPoint (A : Type*) [CommRing A] (x : Fin N → Bool) :
    ∀ {n : ℕ} (P : NBP (Fin N) Bool n) (v : Fin n),
      P.toLabelled.sums (fun l => litValue (bitPoint x : Fin N → A) l) v = (P.paths x v : A)
  | _, target, _ => by simp [toLabelled, paths]
  | _, node P wires, v => by
    induction v using Fin.lastCases with
    | last =>
      rw [toLabelled, LabelledBP.sums_node_last, paths_node_last, Nat.cast_list_sum,
        List.map_map, List.map_map, List.sum_map_filter]
      congr 1
      refine List.map_congr_left fun w _ => ?_
      simp only [Function.comp_apply, litValue_bitPoint, sums_toLabelled_bitPoint A x P w.head]
      cases w.on x <;> simp [bitVal]
    | cast v =>
      rw [toLabelled, LabelledBP.sums_node_castSucc, paths_node_castSucc]
      exact sums_toLabelled_bitPoint A x P v

/-- The value of the labelled program with the literals at a Boolean point is the path count. -/
private theorem value_toLabelled_bitPoint (A : Type*) [CommRing A] (x : Fin N → Bool)
    (P : NBP (Fin N) Bool n) :
    P.toLabelled.value (fun l => litValue (bitPoint x : Fin N → A) l) = (P.pathCount x : A) := by
  cases P with
  | target => simp [toLabelled, LabelledBP.value, LabelledBP.source, pathCount]
  | node P wires =>
    exact (sums_toLabelled_bitPoint A x (node P wires) (Fin.last _)).trans
      (congrArg Nat.cast (paths_node_last P wires x))

/-- The arithmetic circuit has two gates for the constants and at most five for each wire. -/
theorem size_toArith_le (P : NBP (Fin N) Bool n) : (P.toArith R).size ≤ 2 + 5 * P.wireCount := by
  rw [← edgeCount_toLabelled]
  exact LabelledBP.size_toArith_le _ _

/-- **The arithmetic circuit of a branching program is syntactically multilinear.** -/
theorem isSyntacticallyMultilinear_toArith (P : NBP (Fin N) Bool n) :
    (P.toArith R).IsSyntacticallyMultilinear :=
  LabelledBP.isSyntacticallyMultilinear_toArith _ _

/-- **The arithmetic circuit counts paths.** For a read-once program, the circuit at a Boolean
point computes, in every `R`-algebra, the number of paths from the source to the target that the
point switches on. -/
theorem eval_toArith_bitPoint (P : NBP (Fin N) Bool n) (hP : P.IsReadOnce) (A : Type*)
    [CommRing A] [Algebra R A] (x : Fin N → Bool) :
    (P.toArith R).eval (arithInterpretationWith R (algebraMap R A)) (bitPoint x) 0 =
      (P.pathCount x : A) := by
  rw [toArith, LabelledBP.eval_toArith (gadget R) P.toLabelled
    (isReadOnce_iff_toLabelled.mp hP) A (fun l y => litValue y l) (eval_termCircuit R A)]
  exact value_toLabelled_bitPoint A x P

/-- **A read-once program computes the multilinear extension of its path count.** The polynomial
computed by the arithmetic circuit of a read-once program is the multilinear extension of the number
of switched-on paths. -/
theorem eval_toArith_X (P : NBP (Fin N) Bool n) (hP : P.IsReadOnce) :
    (P.toArith R).eval (arithInterpretationWith R C) X 0 =
      multilinearExtension fun x => (P.pathCount x : R) := by
  rw [(isSyntacticallyMultilinear_toArith P).eval_X]
  congr 1
  funext x
  exact P.eval_toArith_bitPoint (R := R) hP R x

/-- In characteristic two a natural number is its parity. -/
private theorem natCast_eq_bitVal_odd [CharP R 2] (k : ℕ) :
    (k : R) = bitVal R (decide (Odd k)) := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simp [bitVal, ← two_mul, h2]
  · simp [bitVal, h2]

/-- In characteristic two the arithmetic circuit of a read-once parity program computes the
multilinear representative of the function it computes by parity. -/
theorem computesMultilinear_toArith [CharP R 2] (P : NBP (Fin N) Bool n) (hP : P.IsReadOnce) :
    (P.toArith R).ComputesMultilinear fun z => decide (P.AcceptsParity z) := by
  rw [Circuit.ComputesMultilinear, eval_toArith_X P hP]
  congr 1
  funext z
  rw [natCast_eq_bitVal_odd]
  rfl

/-- **Syntactically multilinear circuits simulate read-once parity programs.** In characteristic
two, the function computed by parity by a syntactic read-once parity branching program with `w`
wires has a syntactically multilinear circuit with at most `2 + 5 w` gates computing its
multilinear representative [Volk, Claims 2.2 and 2.6][Volk2026]. -/
theorem exists_syntacticallyMultilinear [CharP R 2] (P : NBP (Fin N) Bool n)
    (hP : P.IsReadOnce) :
    ∃ A : Circuit (arithSignature R) N 1, A.IsSyntacticallyMultilinear ∧
      (A.ComputesMultilinear fun z => decide (P.AcceptsParity z)) ∧
      A.size ≤ 2 + 5 * P.wireCount :=
  ⟨P.toArith R, P.isSyntacticallyMultilinear_toArith, P.computesMultilinear_toArith hP,
    P.size_toArith_le⟩

end NBP

end Cslib.BranchingPrograms
