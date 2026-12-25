/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Expanding a matrix in a basis

Given a basis `b` of a module `M` over `R`, a matrix with entries in `M` becomes a matrix with
entries in `R` by writing each entry in coordinates: row `i` is replaced by the rows `(k, i)`,
one for each basis index `k`. Over a field extension `E / F` this is the expansion of a
parity-check matrix over `E` into one over `F` [Roth2006], (5.9), and the subfield row expansion
used for matrix rigidity.

## Main definitions

* `Cslib.ForMathlib.Matrix.basisExpand`: the expansion of a matrix in a basis.

This file is definitions only. Its properties are proved where they are used:
`Cslib.Code.parityCheckCode_basisExpand` (the kernel of the expanded matrix) and
`Cslib.ForMathlib.Matrix.rigidity_le_basisExpand` (expansion does not lower rigidity).

## References

* [R. M. Roth, *Introduction to Coding Theory*, §5.5][Roth2006]
-/

public section

namespace Cslib.ForMathlib.Matrix

variable {R M ι α β : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The expansion of `A : Matrix α β M` in a basis `b` of `M` over `R`: the entry in row `(k, i)`
and column `j` is the `k`-th coordinate of `A i j`. -/
@[expose] noncomputable def basisExpand (b : Module.Basis ι R M) (A : Matrix α β M) :
    Matrix (ι × α) β R :=
  Matrix.of fun ki j => b.repr (A ki.2 j) ki.1

@[simp]
theorem basisExpand_apply (b : Module.Basis ι R M) (A : Matrix α β M) (k : ι) (i : α) (j : β) :
    basisExpand b A (k, i) j = b.repr (A i j) k := rfl

end Cslib.ForMathlib.Matrix
