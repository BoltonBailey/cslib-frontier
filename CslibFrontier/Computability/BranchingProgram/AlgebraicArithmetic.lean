/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.Algebraic
public import CslibFrontier.Computability.Circuit.Arithmetic.SyntacticMultilinear
import CslibFrontier.Computability.BranchingProgram.LabelledArithmetic

/-!
# Arithmetizing read-once algebraic branching programs

Over a commutative ring `R`, reduce every label of an algebraic branching program modulo `z² - z`
in its variable `z`: the polynomial `p` becomes the affine `p 0 + (p 1 - p 0) z`, with the same
values at `0` and `1`, and a constant stays a constant. Summing over the paths from a node to the
target the products of these affine labels agrees with the program at the Boolean points.

`Cslib.BranchingPrograms.ABP.toArith` computes these sums with the arithmetic circuit of the
labelled branching program (`Cslib.BranchingPrograms.LabelledBP.toArith`), with a term circuit of at
most six gates for each affine label: the value of a node is, starting from a `0` shared by all
nodes, the sum over its edges of the affine label of the edge times the value of its head. An edge
is *kept* when some path leads from its head to the target and the coordinate it tests is tested on
no such path. Dropping the other edges makes the circuit syntactically multilinear
(`Cslib.BranchingPrograms.ABP.isSyntacticallyMultilinear_toArith`) and drops nothing that matters in
a read-once program, where a path that tests a coordinate twice never reaches the source
[Anonymous, Section 10.1][Anonymous2026MonotoneCNF]. So a read-once program agreeing with a Boolean
function gives a syntactically multilinear circuit computing its multilinear representative
(`Cslib.BranchingPrograms.ABP.exists_syntacticallyMultilinear`), with two gates for the constants
and at most six for each edge.

## Main definitions

* `Cslib.BranchingPrograms.ABP.toArith`: the arithmetic circuit of an algebraic branching program.

## Main results

* `Cslib.BranchingPrograms.ABP.size_toArith_le`: its size.
* `Cslib.BranchingPrograms.ABP.isSyntacticallyMultilinear_toArith`: it is syntactically
  multilinear.
* `Cslib.BranchingPrograms.ABP.eval_toArith_bitPoint`: for a read-once program it computes the
  program at the Boolean points.
* `Cslib.BranchingPrograms.ABP.eval_toArith_X`: it computes the multilinear extension of the
  program on the cube.
* `Cslib.BranchingPrograms.ABP.computesMultilinear_toArith`: for a read-once program agreeing with a
  Boolean function it computes the multilinear representative of the function.
* `Cslib.BranchingPrograms.ABP.exists_syntacticallyMultilinear`: syntactically multilinear circuits
  simulate read-once algebraic branching programs agreeing with Boolean functions.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Section 10.1][Anonymous2026MonotoneCNF]
-/

public section

namespace Cslib.BranchingPrograms

namespace ABP

open Cslib.Circuits MvPolynomial BitString
open Cslib.Circuits.TermSums (varIn accIn headIn)

universe u

variable {N : ℕ} {R : Type u} [CommRing R]

/-! ### Affine labels and term circuits -/

/-- The affine label at the point `x`: the constant, or `p 0 + (p 1 - p 0) * x i` for the
polynomial `p` in the coordinate `i`. -/
private noncomputable def litValue {A : Type*} [CommRing A] [Algebra R A] (x : Fin N → A) :
    Label R N → A
  | .const c => algebraMap R A c
  | .test i p => algebraMap R A (p.eval 0) + algebraMap R A (p.eval 1 - p.eval 0) * x i

/-- At a Boolean point the affine label is the label. -/
private theorem litValue_bitPoint {A : Type*} [CommRing A] [Algebra R A] (x : Fin N → Bool)
    (l : Label R N) : litValue (bitPoint x : Fin N → A) l = l.value (bitPoint x : Fin N → A) := by
  rcases l with c | ⟨i, p⟩
  · rfl
  · simp only [litValue, Label.value, bitPoint]
    cases x i
    · rw [show bitVal A false = algebraMap R A 0 by simp [bitVal],
        Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, map_zero, mul_zero, add_zero]
    · rw [show bitVal A true = algebraMap R A 1 by simp [bitVal],
        Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, map_one, mul_one, ← map_add,
        add_sub_cancel]

variable (R) in
/-- The gates adding to the sum so far the affine label of an edge times the value of its head:
`acc + c * head` with three gates for a constant, and `acc + (p 0 + (p 1 - p 0) * x i) * head` with
six gates for a polynomial `p` in the coordinate `i`. -/
private noncomputable def termCircuit : Label R N → Circuit (arithSignature R) (N + 2) 1
  | .const c => ⟨(((Program.empty : Program (arithSignature R) (N + 2) 0).gate
      ⟨ArithOp.const c, Fin.elim0⟩).gate ⟨ArithOp.mul, ![Wire.gate 0, Wire.input headIn]⟩).gate
      ⟨ArithOp.add, ![Wire.input accIn, Wire.gate 1]⟩, fun _ => Wire.gate 2⟩
  | .test i p => ⟨((((((Program.empty : Program (arithSignature R) (N + 2) 0).gate
      ⟨ArithOp.const (p.eval 1 - p.eval 0), Fin.elim0⟩).gate
      ⟨ArithOp.mul, ![Wire.gate 0, Wire.input (varIn i)]⟩).gate
      ⟨ArithOp.const (p.eval 0), Fin.elim0⟩).gate ⟨ArithOp.add, ![Wire.gate 2, Wire.gate 1]⟩).gate
      ⟨ArithOp.mul, ![Wire.gate 3, Wire.input headIn]⟩).gate
      ⟨ArithOp.add, ![Wire.input accIn, Wire.gate 4]⟩, fun _ => Wire.gate 5⟩

/-- A term circuit has at most six gates. -/
private theorem size_termCircuit_le (l : Label R N) : (termCircuit R l).size ≤ 6 := by
  rcases l with c | ⟨i, p⟩ <;> simp [termCircuit]

/-- A term circuit adds the affine label times the head to the sum, in every `R`-algebra. -/
private theorem eval_termCircuit (A : Type*) [CommRing A] [Algebra R A] (l : Label R N)
    (y : Fin (N + 2) → A) :
    (termCircuit R l).eval (arithInterpretationWith R (algebraMap R A)) y 0 =
      y accIn + litValue (fun i => y (varIn i)) l * y headIn := by
  rcases l with c | ⟨i, p⟩
  · change y accIn + algebraMap R A c * y headIn = _
    rfl
  · change y accIn + (algebraMap R A (p.eval 0) +
      algebraMap R A (p.eval 1 - p.eval 0) * y (varIn i)) * y headIn = _
    rfl

/-- The output of a term circuit is reached by the sum so far, the head, and the coordinate tested
by the label. -/
private theorem wireSupport_termCircuit_subset (l : Label R N) :
    (termCircuit R l).program.wireSupport ((termCircuit R l).outputs 0) ⊆
      {accIn, headIn} ∪ l.var.toFinset.image varIn := by
  rcases l with c | ⟨i, p⟩
  · change Finset.univ.biUnion ![{accIn}, Finset.univ.biUnion
      ![Finset.univ.biUnion (Fin.elim0 : Fin 0 → Finset (Fin (N + 2))), {headIn}]] ⊆ _
    intro j
    simp [Fin.exists_fin_two]
    tauto
  · change Finset.univ.biUnion ![{accIn}, Finset.univ.biUnion ![Finset.univ.biUnion
      ![Finset.univ.biUnion (Fin.elim0 : Fin 0 → Finset (Fin (N + 2))), Finset.univ.biUnion
        ![Finset.univ.biUnion (Fin.elim0 : Fin 0 → Finset (Fin (N + 2))), {varIn i}]],
      {headIn}]] ⊆ _
    intro j
    simp [Fin.exists_fin_two, Label.var]
    tauto

/-- The multiplications of a term circuit are decomposable when the coordinate tested by the label
does not reach the head. -/
private theorem decomposesOver_termCircuit {n' : ℕ} (l : Label R N)
    (S : Fin (N + 2) → Finset (Fin n')) (hS : ∀ i ∈ l.var, Disjoint (S (varIn i)) (S headIn)) :
    (termCircuit R l).program.DecomposesOver (· = .mul) S := by
  rcases l with c | ⟨i, p⟩
  · have h0 : ((Program.empty : Program (arithSignature R) (N + 2) 0).gate
        ⟨ArithOp.const c, Fin.elim0⟩).wireSupport (Wire.gate 0) = ∅ := by
      exact Program.wireSupport_gate_last_of_arity_eq_zero _ _ rfl
    simp [termCircuit, Program.decomposesOver_gate_iff, Pairwise, Fin.forall_fin_two, h0]
  · have h0 : ((Program.empty : Program (arithSignature R) (N + 2) 0).gate
        ⟨ArithOp.const (p.eval 1 - p.eval 0), Fin.elim0⟩).wireSupport (Wire.gate 0) = ∅ := by
      exact Program.wireSupport_gate_last_of_arity_eq_zero _ _ rfl
    have h3 : (((((Program.empty : Program (arithSignature R) (N + 2) 0).gate
        ⟨ArithOp.const (p.eval 1 - p.eval 0), Fin.elim0⟩).gate
        ⟨ArithOp.mul, ![Wire.gate 0, Wire.input (varIn i)]⟩).gate
        ⟨ArithOp.const (p.eval 0), Fin.elim0⟩).gate
        ⟨ArithOp.add, ![Wire.gate 2, Wire.gate 1]⟩).wireSupport (Wire.gate 3) = {varIn i} := by
      change Finset.univ.biUnion ![Finset.univ.biUnion (Fin.elim0 : Fin 0 → Finset (Fin (N + 2))),
        Finset.univ.biUnion ![Finset.univ.biUnion (Fin.elim0 : Fin 0 → Finset (Fin (N + 2))),
          {varIn i}]] = _
      ext j
      simp [Fin.exists_fin_two]
    have hi := hS i rfl
    simp [termCircuit, Program.decomposesOver_gate_iff, Pairwise, Fin.forall_fin_two, h0, h3, hi,
      hi.symm]

/-! ### The circuit of a branching program -/

variable (R) in
/-- The term gadget of the labels: the term circuits computing the affine labels, which test the
coordinates of the labels. -/
private noncomputable def gadget : LabelledBP.TermGadget R N (Label R N) where
  term := termCircuit R
  var := Label.var
  size := 6
  size_le := size_termCircuit_le
  wireSupport_subset := wireSupport_termCircuit_subset
  decomposesOver := fun l _ S hS => decomposesOver_termCircuit l S hS

variable {n : ℕ}

/-- The *arithmetic circuit* of an algebraic branching program, with every label reduced to its
affine label (`Cslib.BranchingPrograms.LabelledBP.toArith`). -/
noncomputable def toArith (P : ABP R N n) : Circuit (arithSignature R) N 1 :=
  LabelledBP.toArith (gadget R) P

/-- The arithmetic circuit has two gates for the constants and at most six for each edge. -/
theorem size_toArith_le (P : ABP R N n) : P.toArith.size ≤ 2 + 6 * P.edgeCount :=
  LabelledBP.size_toArith_le _ P

/-- **The arithmetic circuit of an algebraic branching program is syntactically multilinear.** -/
theorem isSyntacticallyMultilinear_toArith (P : ABP R N n) :
    P.toArith.IsSyntacticallyMultilinear :=
  LabelledBP.isSyntacticallyMultilinear_toArith _ P

/-- **The arithmetic circuit computes the program on the cube.** For a read-once program, the
circuit at a Boolean point computes, in every `R`-algebra, the value of the program. -/
theorem eval_toArith_bitPoint (P : ABP R N n) (hP : P.IsReadOnce) (A : Type*) [CommRing A]
    [Algebra R A] (x : Fin N → Bool) :
    P.toArith.eval (arithInterpretationWith R (algebraMap R A)) (bitPoint x) 0 =
      P.eval (bitPoint x : Fin N → A) := by
  rw [toArith, LabelledBP.eval_toArith (gadget R) P hP A (fun l y => litValue y l)
    (eval_termCircuit A)]
  exact congrArg (fun w => LabelledBP.value w P) (funext (litValue_bitPoint x))

/-- **A read-once program computes a multilinear extension.** The polynomial computed by the
arithmetic circuit of a read-once program is the multilinear extension of the program on the
cube. -/
theorem eval_toArith_X (P : ABP R N n) (hP : P.IsReadOnce) :
    P.toArith.eval (arithInterpretationWith R C) X 0 =
      multilinearExtension fun x => P.eval (bitPoint x : Fin N → R) := by
  rw [(isSyntacticallyMultilinear_toArith P).eval_X]
  congr 1
  funext x
  exact P.eval_toArith_bitPoint hP R x

/-- The arithmetic circuit of a read-once program agreeing with a Boolean function computes the
multilinear representative of the function. -/
theorem computesMultilinear_toArith (P : ABP R N n) (hP : P.IsReadOnce)
    {f : (Fin N → Bool) → Bool} (hf : P.AgreesWith f) : P.toArith.ComputesMultilinear f := by
  rw [Circuit.ComputesMultilinear, eval_toArith_X P hP]
  exact congrArg _ (funext hf)

/-- **Syntactically multilinear circuits simulate read-once algebraic branching programs.** A
syntactic read-once algebraic branching program over `R` with `s` edges agreeing with a Boolean
function on the cube gives a syntactically multilinear circuit with at most `2 + 6 s` gates
computing its multilinear representative [Anonymous, Section 10.1][Anonymous2026MonotoneCNF]. -/
theorem exists_syntacticallyMultilinear (P : ABP R N n) (hP : P.IsReadOnce)
    {f : (Fin N → Bool) → Bool} (hf : P.AgreesWith f) :
    ∃ A : Circuit (arithSignature R) N 1, A.IsSyntacticallyMultilinear ∧ A.ComputesMultilinear f ∧
      A.size ≤ 2 + 6 * P.edgeCount :=
  ⟨P.toArith, P.isSyntacticallyMultilinear_toArith, P.computesMultilinear_toArith hP hf,
    P.size_toArith_le⟩

end ABP

end Cslib.BranchingPrograms
