/-
Copyright (c) 2026 Alexey Cherepanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Cherepanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Logics.Propositional.ExtendedFrege
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Superpolynomial refutation size conjectures for Frege and Extended Frege

Using the canonical Extended Frege derivation system (`Cslib.Logic.PL.EF.IsProof`) and total
symbol-size measures (`Cslib.Logic.PL.Frege.proofSize`,
`Cslib.Logic.PL.Frege.RefutableInSymbolSize`, `Cslib.Logic.PL.EF.RefutableInSize`), this
module states the central open proof-complexity conjectures that Frege and Extended Frege are not
polynomially bounded on unsatisfiable CNF formulas
(`Cslib.Logic.PL.Frege.SuperpolynomialSymbolLowerBound`,
`Cslib.Logic.PL.EF.SuperpolynomialLowerBound`) [Cook and Reckhow][CookReckhow1979],
[Krajíček, Section 1][Krajicek2019].

Because every Frege derivation embeds into Extended Frege with identical lines and symbol size
(`Cslib.Logic.PL.Frege.IsProof.toEF`), superpolynomial Extended Frege lower bounds imply
superpolynomial Frege symbol-size lower bounds
(`Cslib.Logic.PL.EF.SuperpolynomialLowerBound.frege`).

## Main definitions

* `Cslib.Logic.PL.EF.PolynomiallyBounded`, `Cslib.Logic.PL.EF.SuperpolynomialLowerBound`:
  polynomial symbol-size boundedness of Extended Frege refutations on `UNSAT` and its negation
  [CookReckhow1979], [Krajicek2019, Section 1].
* `Cslib.Logic.PL.Frege.SymbolPolynomiallyBounded`,
  `Cslib.Logic.PL.Frege.SuperpolynomialSymbolLowerBound`: polynomial symbol-size boundedness of
  Frege refutations on `UNSAT` and its negation [CookReckhow1979], [Krajicek2019, Section 1].

## Main results

* `Cslib.Logic.PL.EF.PolynomiallyBounded.of_frege`: polynomial symbol-size Frege refutations imply
  polynomial symbol-size Extended Frege refutations.
* `Cslib.Logic.PL.EF.SuperpolynomialLowerBound.frege`: superpolynomial Extended Frege lower bounds
  imply superpolynomial Frege symbol-size lower bounds.

## References

* [S. A. Cook, R. A. Reckhow, *The relative efficiency of propositional proof
  systems*][CookReckhow1979]
* [J. Krajíček, *The Cook-Reckhow definition*, Section 1][Krajicek2019]
-/

public section

namespace Cslib.Logic.PL

open Cslib.Complexity

/-- **Frege is polynomially bounded in symbol size** on `UNSAT` [CookReckhow1979]: for some
polynomial `p`, every unsatisfiable CNF `φ` has a Frege refutation of `φ.map Clause.toFormula`
within total symbol size (`Frege.proofSize`) `p(|encCNF φ|)`. -/
@[expose] def Frege.SymbolPolynomiallyBounded : Prop :=
  ∃ p : Polynomial ℕ, ∀ φ ∈ UNSAT,
    Frege.RefutableInSymbolSize (φ.map Clause.toFormula) (p.eval (encCNF φ).length)

/-- **Superpolynomial Frege symbol-size lower bound**, as a hypothesis [CookReckhow1979],
[Krajicek2019, Section 1]. -/
@[expose] def Frege.SuperpolynomialSymbolLowerBound : Prop :=
  ¬Frege.SymbolPolynomiallyBounded

/-- **Extended Frege (`EF`) is polynomially bounded** on `UNSAT` [CookReckhow1979]: for some
polynomial `p`, every unsatisfiable CNF `φ` has an `EF` refutation of `φ.map Clause.toFormula`
within symbol size `p(|encCNF φ|)`. -/
@[expose] def EF.PolynomiallyBounded : Prop :=
  ∃ p : Polynomial ℕ, ∀ φ ∈ UNSAT,
    EF.RefutableInSize (φ.map Clause.toFormula) (p.eval (encCNF φ).length)

/-- **Superpolynomial Extended Frege (`EF`) lower bound**, as a hypothesis [CookReckhow1979],
[Krajicek2019, Section 1]: no polynomial bounds the `Frege.proofSize` of `EF` refutations across all
unsatisfiable CNF formulas. -/
@[expose] def EF.SuperpolynomialLowerBound : Prop :=
  ¬EF.PolynomiallyBounded

/-- Polynomial symbol-size Frege refutations embed directly into Extended Frege via
`Frege.IsProof.toEF`. -/
theorem EF.PolynomiallyBounded.of_frege (h : Frege.SymbolPolynomiallyBounded) :
    EF.PolynomiallyBounded := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p, fun φ hφ => ?_⟩
  obtain ⟨L, hL, hbot, hsize⟩ := hp φ hφ
  exact (hL.toEF ⊥).derivableInSize hbot hsize

/-- Superpolynomial Extended Frege lower bounds imply superpolynomial Frege symbol-size lower
bounds. -/
theorem EF.SuperpolynomialLowerBound.frege (h : EF.SuperpolynomialLowerBound) :
    Frege.SuperpolynomialSymbolLowerBound :=
  fun hF => h (.of_frege hF)

end Cslib.Logic.PL
