/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
import CslibFrontier.Tactic.TotalDegree

/-!
# The product encoding of clauses with `1` read as false

`Cslib.Logic.PL.Clause.toBoolPoly` (`CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean`)
reads `1` as true: a clause becomes `∏_{v ∈ c} (1 - X v) * ∏_{¬v ∈ c} X v`. Mikša and Nordström
[MiksaNordstrom2024, equation (2.2)] read `1` as false: the clause `⋁_{x ∈ L⁺} x ∨ ⋁_{y ∈ L⁻} ¬y`
becomes `∏_{x ∈ L⁺} x * ∏_{y ∈ L⁻} (1 - y)`, the product of the truth polynomials of its literals
(`Cslib.Logic.PL.Clause.toDualBoolPoly`). The two encodings are exchanged by the substitution
`X v ↦ 1 - X v` (`Cslib.Logic.PL.Clause.aeval_one_sub_X_toBoolPoly`), which preserves the total
degree but not the number of monomials: over a nontrivial coefficient ring, a clause of `n`
positive literals on distinct variables, such as a pigeon clause, is one monomial here and `2 ^ n`
monomials in the other (over the zero ring every polynomial is `0`, and a repeated variable can
change the count, for instance in characteristic two). Size bounds for polynomial calculus
refutations of a CNF formula depend on the encoding; this one is that of the source.

## Main definitions

* `Cslib.Logic.PL.Clause.toDualBoolPoly`, `Cslib.Logic.PL.CNF.toDualBoolPolys`: the clause
  polynomials with `1` read as false.

## Main results

* `Cslib.Logic.PL.Clause.aeval_one_sub_X_toBoolPoly`,
  `Cslib.Logic.PL.Clause.aeval_one_sub_X_toDualBoolPoly`: the substitution `X v ↦ 1 - X v`
  exchanges the two encodings.
* `Cslib.Logic.PL.Clause.totalDegree_toDualBoolPoly_le`: a clause polynomial has total degree at
  most the number of literals.

## References

* [M. Mikša, J. Nordström, *A generalized method for proving polynomial calculus degree lower
  bounds*][MiksaNordstrom2024]
-/

public section

open MvPolynomial

namespace Cslib.Logic.PL

variable {V : Type*}

/-- The polynomial of a clause with `1` read as false: the product of the truth polynomials of its
literals, `X v` for `v` and `1 - X v` for `¬v`. This is the encoding `(2.2)` of
[MiksaNordstrom2024]. -/
@[expose] noncomputable def Clause.toDualBoolPoly (R : Type*) [CommRing R] (c : Clause V) :
    MvPolynomial V R :=
  (c.map (Literal.truthPoly R)).prod

/-- The clause polynomials of a CNF formula with `1` read as false. -/
@[expose] noncomputable def CNF.toDualBoolPolys (R : Type*) [CommRing R] (φ : CNF V) :
    List (MvPolynomial V R) :=
  φ.map (Clause.toDualBoolPoly R)

variable {R : Type*} [CommRing R]

/-- The empty clause has polynomial `1`. -/
@[simp] theorem Clause.toDualBoolPoly_nil : Clause.toDualBoolPoly R ([] : Clause V) = 1 := by
  simp [Clause.toDualBoolPoly]

/-- Adding a literal `l` multiplies the clause polynomial by `truthPoly l`. -/
@[simp] theorem Clause.toDualBoolPoly_cons (l : Literal V) (c : Clause V) :
    Clause.toDualBoolPoly R (l :: c) = l.truthPoly R * c.toDualBoolPoly R := by
  simp [Clause.toDualBoolPoly]

/-- The substitution `X v ↦ 1 - X v` sends the truth polynomial of a literal to its complement. -/
theorem Literal.aeval_one_sub_X_truthPoly (l : Literal V) :
    aeval (fun v : V => (1 : MvPolynomial V R) - X v) (l.truthPoly R) = 1 - l.truthPoly R := by
  obtain ⟨v, b⟩ := l
  cases b <;> simp [Literal.truthPoly]

/-- The substitution `X v ↦ 1 - X v` sends the clause polynomial with `1` read as true to the one
with `1` read as false. -/
theorem Clause.aeval_one_sub_X_toBoolPoly (c : Clause V) :
    aeval (fun v : V => (1 : MvPolynomial V R) - X v) (c.toBoolPoly R) = c.toDualBoolPoly R := by
  induction c with
  | nil => simp
  | cons l c ih => simp [Clause.toBoolPoly_cons, ih, Literal.aeval_one_sub_X_truthPoly]

/-- The substitution `X v ↦ 1 - X v` sends the clause polynomial with `1` read as false to the one
with `1` read as true. -/
theorem Clause.aeval_one_sub_X_toDualBoolPoly (c : Clause V) :
    aeval (fun v : V => (1 : MvPolynomial V R) - X v) (c.toDualBoolPoly R) = c.toBoolPoly R := by
  induction c with
  | nil => simp
  | cons l c ih => simp [Clause.toBoolPoly_cons, ih, Literal.aeval_one_sub_X_truthPoly]

/-- A clause polynomial has total degree at most the number of literals. -/
theorem Clause.totalDegree_toDualBoolPoly_le (c : Clause V) :
    (c.toDualBoolPoly R).totalDegree ≤ c.length := by
  induction c with
  | nil => simp
  | cons l c ih => total_degree [Clause.toDualBoolPoly_cons, List.length_cons,
      Literal.totalDegree_truthPoly_le]

end Cslib.Logic.PL
