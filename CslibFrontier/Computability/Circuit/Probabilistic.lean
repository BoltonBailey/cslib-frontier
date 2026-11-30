/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.SyntacticMultilinear
public import CslibFrontier.Computability.Circuit.Simulation
public import Mathlib.Data.Fin.VecNotation

/-!
# Decomposable probabilistic circuits

A *probabilistic circuit* over Boolean variables is a circuit whose input units compute functions of
one variable, and whose other units compute products of their children or weighted sums of their
children. It is *decomposable* when the children of every product reach disjoint sets of variables.
The manuscript of #8623 allows weights and input functions of either sign
[Anonymous, Section 10.2][Anonymous2026MonotoneCNF].

Here a probabilistic circuit over a commutative ring `R` is a circuit over
`Cslib.Circuits.Probabilistic.signature R`, with three kinds of units:

* a *leaf* `leaf g`, with `g : Bool → R`, reads one wire `z` and computes
  `g false * (1 - z) + g true * z`, the affine function agreeing with `g` on `0` and `1`;
* a product `mul` of two wires;
* a weighted sum `sum a b` of two wires, `a * u + b * v`.

Products and weighted sums of larger fan-in are trees of binary units, so a circuit with `s` edges
has at most `s` units. In the manuscript the leaves read input variables; here a leaf may read any
wire, which only strengthens the simulation. The circuit computes a function on the Boolean cube
(`Cslib.Circuits.Probabilistic.interpretation` at the Boolean points).

Each unit is computed by a small arithmetic circuit, with at most five gates
(`Cslib.Circuits.Probabilistic.toArith`). Decomposable products become syntactically multilinear
multiplications, so syntactically multilinear circuits simulate decomposable probabilistic circuits
with linear overhead. A decomposable probabilistic circuit computing a nonzero multiple of a Boolean
function on the cube, over a field, gives a syntactically multilinear circuit computing its
multilinear representative (`Cslib.Circuits.Probabilistic.exists_syntacticallyMultilinear`), as in
the proof of Corollary 5 of the manuscript.

## Main definitions

* `Cslib.Circuits.Probabilistic.signature`: leaves, products and weighted sums.
* `Cslib.Circuits.Probabilistic.interpretation`: their values.
* `Cslib.Circuits.Probabilistic.toArith`: the arithmetic circuit of a probabilistic circuit.

## Main results

* `Cslib.Circuits.Probabilistic.isSyntacticallyMultilinear_toArith`: the arithmetic circuit of a
  decomposable probabilistic circuit is syntactically multilinear.
* `Cslib.Circuits.Probabilistic.eval_toArith_X`: it computes the multilinear extension of the
  function of the probabilistic circuit on the cube.
* `Cslib.Circuits.Probabilistic.exists_syntacticallyMultilinear`: syntactically multilinear
  circuits simulate decomposable probabilistic circuits computing nonzero multiples of Boolean
  functions.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Section 10.2][Anonymous2026MonotoneCNF]
-/

public section

namespace Cslib.Circuits

open MvPolynomial BitString

universe u

variable {n : ℕ}

namespace Probabilistic

/-! ### The model -/

variable (R : Type u)

/-- The units of a probabilistic circuit over `R`: a leaf reading one wire with values given by a
function `Bool → R`, a product of two wires, and a weighted sum of two wires. -/
inductive Op : Type u
  /-- A leaf: the affine function of its wire with values `g false` and `g true` at `0` and
  `1`. -/
  | leaf (g : Bool → R)
  /-- A product of two wires. -/
  | mul
  /-- A weighted sum `a * u + b * v` of two wires. -/
  | sum (a b : R)

/-- Whether a unit is a product is decidable, so decomposability is decidable. -/
instance : DecidablePred fun op : Op R => op = .mul
  | .leaf _ => isFalse (by simp)
  | .mul => isTrue rfl
  | .sum _ _ => isFalse (by simp)

/-- A leaf reads one wire; products and weighted sums read two. -/
abbrev Op.arity : Op R → ℕ
  | .leaf _ => 1
  | .mul => 2
  | .sum _ _ => 2

/-- The *probabilistic signature*: leaves, products and weighted sums. -/
abbrev signature : Signature.{u} where
  Op := Op R
  Arity := Op.arity R

variable {R} [CommRing R]

/-- The values of the units in an `R`-algebra: a leaf `g` computes
`g false * (1 - z) + g true * z`, a product multiplies and a weighted sum adds with weights. -/
@[expose] def interpretationIn (A : Type*) [CommRing A] [Algebra R A] :
    Interpretation (signature R) A
  | .leaf g, x => algebraMap R A (g false) * (1 - x 0) + algebraMap R A (g true) * x 0
  | .mul, x => x 0 * x 1
  | .sum a b, x => algebraMap R A a * x 0 + algebraMap R A b * x 1

@[simp] theorem interpretationIn_leaf (A : Type*) [CommRing A] [Algebra R A] (g : Bool → R)
    (x : Fin 1 → A) :
    interpretationIn A (.leaf g) x =
      algebraMap R A (g false) * (1 - x 0) + algebraMap R A (g true) * x 0 :=
  rfl

@[simp] theorem interpretationIn_mul (A : Type*) [CommRing A] [Algebra R A] (x : Fin 2 → A) :
    interpretationIn A (.mul : Op R) x = x 0 * x 1 :=
  rfl

@[simp] theorem interpretationIn_sum (A : Type*) [CommRing A] [Algebra R A] (a b : R)
    (x : Fin 2 → A) :
    interpretationIn A (.sum a b) x = algebraMap R A a * x 0 + algebraMap R A b * x 1 :=
  rfl

variable (R) in
/-- The values of the units in `R`. On the Boolean points of `R`, a probabilistic circuit computes
its function on the cube. -/
abbrev interpretation : Interpretation (signature R) R :=
  interpretationIn R

/-- A leaf at a Boolean point takes the value of its function. -/
theorem interpretation_leaf_bitVal (g : Bool → R) (b : Bool) :
    interpretation R (.leaf g) ![bitVal R b] = g b := by
  cases b <;> simp [bitVal]

/-! ### The arithmetic circuit -/

variable (R) in
/-- An arithmetic circuit for each unit: `g false + (g true - g false) * z` with four gates for a
leaf, one multiplication for a product, and `a * u + b * v` with five gates for a weighted
sum. -/
private def arithImpl : ∀ op : Op R, Circuit (arithSignature R) ((signature R).Arity op) 1
  | .leaf g => ⟨((((Program.empty : Program (arithSignature R) 1 0).gate
      ⟨ArithOp.const (g true - g false), Fin.elim0⟩).gate
      ⟨ArithOp.mul, ![Wire.gate 0, Wire.input 0]⟩).gate
      ⟨ArithOp.const (g false), Fin.elim0⟩).gate ⟨ArithOp.add, ![Wire.gate 2, Wire.gate 1]⟩,
      fun _ => Wire.gate 3⟩
  | .mul => ⟨(Program.empty : Program (arithSignature R) 2 0).gate
      ⟨ArithOp.mul, ![Wire.input 0, Wire.input 1]⟩, fun _ => Wire.gate 0⟩
  | .sum a b => ⟨(((((Program.empty : Program (arithSignature R) 2 0).gate
      ⟨ArithOp.const a, Fin.elim0⟩).gate ⟨ArithOp.mul, ![Wire.gate 0, Wire.input 0]⟩).gate
      ⟨ArithOp.const b, Fin.elim0⟩).gate ⟨ArithOp.mul, ![Wire.gate 2, Wire.input 1]⟩).gate
      ⟨ArithOp.add, ![Wire.gate 1, Wire.gate 3]⟩, fun _ => Wire.gate 4⟩

/-- Each replacement circuit has at most five gates. -/
private theorem size_arithImpl_le (op : Op R) : (arithImpl R op).size ≤ 5 := by
  cases op <;> simp [arithImpl]

/-- Each replacement circuit computes its unit in every `R`-algebra. -/
private theorem computes_arithImpl (A : Type*) [CommRing A] [Algebra R A] (op : Op R) :
    (arithImpl R op).Computes (arithInterpretationWith R (algebraMap R A))
      (single (interpretationIn A op)) := by
  intro x
  funext j
  cases op with
  | leaf g =>
    change algebraMap R A (g false) + algebraMap R A (g true - g false) * x 0 = _
    simp only [interpretationIn, map_sub, single]
    ring
  | mul => rfl
  | sum a b => rfl

/-- Each replacement circuit unions the supports of its arguments. -/
private theorem computes_arithImpl_support (op : Op R) :
    (arithImpl R op).Computes (supportInterpretation (arithSignature R) n)
      (single (supportInterpretation (signature R) n op)) := by
  intro S
  funext j
  cases op with
  | leaf g =>
    change Finset.univ.biUnion ![Finset.univ.biUnion (Fin.elim0 : Fin 0 → Finset (Fin n)),
      Finset.univ.biUnion ![Finset.univ.biUnion (Fin.elim0 : Fin 0 → Finset (Fin n)), S 0]] =
        Finset.univ.biUnion S
    ext
    simp [Fin.exists_fin_two]
  | mul =>
    change Finset.univ.biUnion ![S 0, S 1] = Finset.univ.biUnion S
    ext
    simp [Fin.exists_fin_two]
  | sum a b =>
    change Finset.univ.biUnion ![Finset.univ.biUnion ![Finset.univ.biUnion
      (Fin.elim0 : Fin 0 → Finset (Fin n)), S 0], Finset.univ.biUnion ![Finset.univ.biUnion
      (Fin.elim0 : Fin 0 → Finset (Fin n)), S 1]] = Finset.univ.biUnion S
    ext
    simp [Fin.exists_fin_two]

/-- The multiplications of each replacement circuit are decomposable over the supports of its
arguments, when these are disjoint for a product. -/
private theorem decomposesOver_arithImpl (op : Op R)
    (S : Fin ((signature R).Arity op) → Finset (Fin n))
    (hS : op = .mul → Pairwise fun a b => Disjoint (S a) (S b)) :
    (arithImpl R op).program.DecomposesOver (· = .mul) S := by
  cases op with
  | leaf g =>
    have h0 : ((Program.empty : Program (arithSignature R) 1 0).gate
        ⟨ArithOp.const (g true - g false), Fin.elim0⟩).wireSupport (Wire.gate 0) = ∅ := by
      change Finset.univ.biUnion (Fin.elim0 : Fin 0 → Finset (Fin 1)) = ∅
      simp
    simp [arithImpl, Program.decomposesOver_gate_iff, Pairwise, Fin.forall_fin_two, h0]
  | mul =>
    simp only [arithImpl, Program.decomposesOver_gate_iff, Program.decomposesOver_empty,
      true_and]
    intro _ a b hab
    have := hS rfl hab
    fin_cases a <;> fin_cases b <;> simp_all [Disjoint.symm]
  | sum a b =>
    have h0 : ((Program.empty : Program (arithSignature R) 2 0).gate
        ⟨ArithOp.const a, Fin.elim0⟩).wireSupport (Wire.gate 0) = ∅ := by
      change Finset.univ.biUnion (Fin.elim0 : Fin 0 → Finset (Fin 2)) = ∅
      simp
    have h2 : ((((Program.empty : Program (arithSignature R) 2 0).gate
        ⟨ArithOp.const a, Fin.elim0⟩).gate ⟨ArithOp.mul, ![Wire.gate 0, Wire.input 0]⟩).gate
        ⟨ArithOp.const b, Fin.elim0⟩).wireSupport (Wire.gate 2) = ∅ := by
      change Finset.univ.biUnion (Fin.elim0 : Fin 0 → Finset (Fin 2)) = ∅
      simp
    simp [arithImpl, Program.decomposesOver_gate_iff, Pairwise, Fin.forall_fin_two, h0, h2]

/-! ### Simulation by syntactically multilinear circuits -/

variable {m : ℕ}

variable (R) in
/-- The arithmetic circuit of a probabilistic circuit: every unit replaced by its arithmetic
circuit. -/
def toArith (c : Circuit (signature R) n m) : Circuit (arithSignature R) n m :=
  c.simulate (arithImpl R)

/-- The arithmetic circuit has at most five gates for each unit. -/
theorem size_toArith_le (c : Circuit (signature R) n m) : (toArith R c).size ≤ 5 * c.size :=
  c.program.cost_le_mul size_arithImpl_le

/-- The arithmetic circuit computes the values of the units in every `R`-algebra. -/
private theorem eval_toArith (c : Circuit (signature R) n m) (A : Type*) [CommRing A]
    [Algebra R A] :
    (toArith R c).eval (arithInterpretationWith R (algebraMap R A)) = c.eval (interpretationIn A) :=
  c.eval_simulate _ (computes_arithImpl A)

/-- **The arithmetic circuit of a decomposable probabilistic circuit is syntactically
multilinear**: its multiplications come from decomposable products and from multiplications by
constants. -/
theorem isSyntacticallyMultilinear_toArith {c : Circuit (signature R) n m}
    (hc : c.program.IsDecomposableAt (· = .mul)) : (toArith R c).IsSyntacticallyMultilinear :=
  c.program.isDecomposableAt_simulateProgram _ computes_arithImpl_support
    (fun op S hS => decomposesOver_arithImpl op S hS) hc

/-- **A decomposable probabilistic circuit computes the multilinear extension of its function.**
The polynomial computed by its arithmetic circuit at each output is the multilinear extension of
the function the probabilistic circuit computes on the cube. -/
theorem eval_toArith_X {c : Circuit (signature R) n m}
    (hc : c.program.IsDecomposableAt (· = .mul)) (j : Fin m) :
    (toArith R c).eval (arithInterpretationWith R C) X j =
      multilinearExtension fun x => c.eval (interpretation R) (bitPoint x) j := by
  refine ((toArith R c).program.trace_eq_multilinearExtension
    (isSyntacticallyMultilinear_toArith hc) id ((toArith R c).outputs j)).trans ?_
  congr 1
  funext x
  have := congrFun (congrFun (eval_toArith c R) (bitPoint x)) j
  simp only [Circuit.eval, Function.comp_apply, Algebra.algebraMap_self] at this
  rw [show arithInterpretationWith R id = arithInterpretationWith R (RingHom.id R) from rfl, this]
  rfl

/-- **Syntactically multilinear circuits simulate decomposable probabilistic circuits.** Over a
field, if a decomposable probabilistic circuit with `s` units computes on the cube a nonzero
multiple `k` of a Boolean function, then the function has a syntactically multilinear circuit with
at most `5 s + 2` gates computing its multilinear representative. This is the reduction in the
proof of Corollary 5 of the manuscript [Anonymous, Section 10.2][Anonymous2026MonotoneCNF]. -/
theorem exists_syntacticallyMultilinear {K : Type u} [Field K] {c : Circuit (signature K) n 1}
    (hc : c.program.IsDecomposableAt (· = .mul)) {f : (Fin n → Bool) → Bool} {k : K} (hk : k ≠ 0)
    (hf : ∀ x, c.eval (interpretation K) (bitPoint x) 0 = k * bitVal K (f x)) :
    ∃ A : Circuit (arithSignature K) n 1, A.IsSyntacticallyMultilinear ∧ A.ComputesMultilinear f ∧
      A.size ≤ 5 * c.size + 2 := by
  refine ⟨(toArith K c).mulConst k⁻¹,
    Circuit.IsSyntacticallyMultilinear.mulConst (isSyntacticallyMultilinear_toArith hc) _, ?_,
    by rw [Circuit.size_mulConst]; have := size_toArith_le c; omega⟩
  rw [Circuit.ComputesMultilinear, Circuit.eval_mulConst, eval_toArith_X hc, funext hf,
    multilinearExtension, multilinearExtension, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_assoc, ← map_mul, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]

end Probabilistic

end Cslib.Circuits
