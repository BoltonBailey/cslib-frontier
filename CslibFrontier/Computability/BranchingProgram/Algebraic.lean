/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.Labelled
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Syntactic read-once algebraic branching programs

An *algebraic branching program* over a commutative semiring `F` is a directed acyclic multigraph
with a source and a target whose edges are labelled by constants of `F` or by univariate
polynomials in one input coordinate, which the edge is said to *test*. It computes the sum, over the
paths from the source to the target, of the products of the labels. It is *syntactically read-once*
when no coordinate is tested twice on any path from the source to the target; each path may test
the coordinates in its own order [Anonymous, Section 10.1][Anonymous2026MonotoneCNF].

Here an algebraic branching program is a labelled branching program
(`Cslib.BranchingPrograms.LabelledBP`) with labels `ABP.Label F N`: its nodes are in topological
order, from the target to the source, and its size is its number of edges (`LabelledBP.edgeCount`).
It *agrees with* a Boolean function when its value at every Boolean point is the value of the
function, `0` or `1` (`ABP.AgreesWith`).

Unlike the oblivious programs of `Cslib.Circuits.Arithmetic.IsROABP`, the order of the coordinates
may change from path to path.

Mathematically, a read-once parity branching program is the case of `F₂` with labels `z`, `1 + z`
and the constant `1`, and a mod-`p` program whose path count is the Boolean output in `F_p` also
agrees with the function it computes. This file does not map these programs to `ABP`:
`Cslib.BranchingPrograms.NBP` stays a separate type, with its own arithmetic circuit
(`Cslib.BranchingPrograms.NBP.toArith`) built on the same labelled programs.

## Main definitions

* `Cslib.BranchingPrograms.ABP`: algebraic branching programs.
* `Cslib.BranchingPrograms.ABP.eval`: the value of a program.
* `Cslib.BranchingPrograms.ABP.IsReadOnce`: the syntactic read-once condition.
* `Cslib.BranchingPrograms.ABP.AgreesWith`: agreement with a Boolean function on the cube.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Section 10.1][Anonymous2026MonotoneCNF]
-/

@[expose] public section

namespace Cslib.BranchingPrograms

/-- The label of an edge of an algebraic branching program over `F` on inputs `Fin N`: a constant,
or a univariate polynomial in one coordinate. -/
inductive ABP.Label (F : Type*) [Semiring F] (N : ℕ) where
  /-- A constant. -/
  | const (c : F)
  /-- The polynomial `p` in the coordinate `i`. -/
  | test (i : Fin N) (p : Polynomial F)

/-- An *algebraic branching program* over `F` on inputs `Fin N`, with `n` nodes in topological
order: a labelled branching program whose labels are constants or univariate polynomials in one
coordinate. -/
abbrev ABP (F : Type*) [Semiring F] (N n : ℕ) : Type _ :=
  LabelledBP (ABP.Label F N) n

namespace ABP

variable {F : Type*} [CommSemiring F] {N n : ℕ}

/-- The coordinate tested by a label, if any. -/
def Label.var : Label F N → Option (Fin N)
  | .const _ => none
  | .test i _ => some i

/-- The value of a label at the point `x`. -/
noncomputable def Label.value {A : Type*} [CommSemiring A] [Algebra F A] (x : Fin N → A) :
    Label F N → A
  | .const c => algebraMap F A c
  | .test i p => Polynomial.aeval (x i) p

/-- The *value* of a program at `x`: the sum over the paths from the source to the target of the
products of the labels. -/
noncomputable def eval {A : Type*} [CommSemiring A] [Algebra F A] (x : Fin N → A)
    (P : ABP F N n) : A :=
  LabelledBP.value (fun l => l.value x) P

/-- A program is *syntactically read-once* when no coordinate is tested twice on any path from the
source to the target. -/
def IsReadOnce (P : ABP F N n) : Prop :=
  LabelledBP.IsReadOnce Label.var P

/-- A program over a commutative ring *agrees with* a Boolean function when its value at every
Boolean point is the value of the function, `0` or `1`. -/
def AgreesWith {F : Type*} [CommRing F] (P : ABP F N n) (f : (Fin N → Bool) → Bool) : Prop :=
  ∀ x, P.eval (BitString.bitPoint x : Fin N → F) = BitString.bitVal F (f x)

end ABP

end Cslib.BranchingPrograms
