/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.ExtendedFrege
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
import Mathlib.Tactic.Ring

/-!
# Proposition arithmetization and CNF clause compatibility for `IPS`

Maps propositional formulas to multivariate polynomials over an arbitrary commutative ring `R`
with `1 = true` and `0 = false` (`Cslib.Logic.PL.Proposition.truthPoly`), together with the
complementary falsity polynomial `1 - truthPoly` (`Cslib.Logic.PL.Proposition.falsityPoly`), and
connects `Frege/Resolution`'s `Clause.toFormula` directly to `Algebraic/CNF/Boolean`'s
`Clause.toBoolPoly` via `Cslib.Logic.PL.Clause.falsityPoly_toFormula` [GrochowPitassi2018].

## Main definitions

* `Cslib.Logic.PL.Proposition.truthPoly`: arithmetic truth polynomial (`1 = true`, `0 = false`).
* `Cslib.Logic.PL.Proposition.falsityPoly`: arithmetic falsity polynomial (`1 - truthPoly`).

## Main results

* `Cslib.Logic.PL.Proposition.eval_truthPoly`, `Cslib.Logic.PL.Proposition.eval_falsityPoly`:
  pointwise Boolean-cube evaluation.
* `Cslib.Logic.PL.Proposition.aeval_truthPoly_congr`,
  `Cslib.Logic.PL.Proposition.aeval_falsityPoly_congr`: dependence only on `Proposition.atoms`.
* `Cslib.Logic.PL.Clause.falsityPoly_toFormula`,
  `Cslib.Logic.PL.Clause.falsityPoly_toFormula_of_nodup`: exact equality with `Clause.toBoolPoly`.

## References

* [J. A. Grochow, T. Pitassi, *Circuit Complexity, Proof Complexity, and Polynomial Identity
  Testing: The Ideal Proof System*][GrochowPitassi2018]
-/

public section

namespace Cslib.Logic.PL

open MvPolynomial Cslib.BitString Cslib.Logic.PL.Algebraic

variable {V : Type*}

/-- Arithmetic truth polynomial (`1 = true`, `0 = false`) of a proposition over a commutative
ring `R` [GrochowPitassi2018]. -/
@[expose] noncomputable def Proposition.truthPoly (R : Type*) [CommRing R] :
    Proposition V → MvPolynomial V R
  | .atom v => X v
  | .falsum => 0
  | .and A B => A.truthPoly R * B.truthPoly R
  | .or A B => 1 - (1 - A.truthPoly R) * (1 - B.truthPoly R)
  | .imp A B => 1 - A.truthPoly R * (1 - B.truthPoly R)

/-- Arithmetic falsity polynomial (`0 = true`, `1 = false`), matching `Clause.toBoolPoly R`. -/
@[expose] noncomputable def Proposition.falsityPoly (R : Type*) [CommRing R]
    (φ : Proposition V) : MvPolynomial V R :=
  1 - φ.truthPoly R

variable {R : Type*} [CommRing R]

@[simp] theorem Proposition.truthPoly_atom (v : V) :
    (Proposition.atom v).truthPoly R = X v := rfl

@[simp] theorem Proposition.truthPoly_falsum :
    (Proposition.falsum : Proposition V).truthPoly R = 0 := rfl

@[simp] theorem Proposition.truthPoly_bot :
    ((⊥ : Frege.Formula V)).truthPoly R = 0 := rfl

@[simp] theorem Proposition.falsityPoly_bot :
    ((⊥ : Frege.Formula V)).falsityPoly R = 1 := by
  simp [Proposition.falsityPoly]

@[simp] theorem Proposition.truthPoly_neg (A : Proposition V) :
    (Proposition.neg A).truthPoly R = 1 - A.truthPoly R := by
  change 1 - A.truthPoly R * (1 - 0) = 1 - A.truthPoly R
  ring

/-- Pointwise Boolean-cube evaluation of `Proposition.truthPoly`. -/
theorem Proposition.eval_truthPoly (σ : V → Bool) (φ : Proposition V) :
    MvPolynomial.eval (bitPoint σ) (φ.truthPoly R) = if φ.eval σ then 1 else 0 := by
  induction φ with
  | atom v => cases h : σ v <;> simp [truthPoly, Proposition.eval, bitPoint, bitVal, h]
  | falsum => simp [truthPoly, Proposition.eval]
  | and A B ihA ihB =>
    simp only [truthPoly, map_mul, ihA, ihB, Proposition.eval_and_bool]
    by_cases hA : A.eval σ = true <;> by_cases hB : B.eval σ = true <;> simp [hA, hB]
  | or A B ihA ihB =>
    simp only [truthPoly, map_sub, map_one, map_mul, ihA, ihB, Proposition.eval_or_bool]
    by_cases hA : A.eval σ = true <;> by_cases hB : B.eval σ = true <;> simp [hA, hB]
  | imp A B ihA ihB =>
    simp only [truthPoly, map_sub, map_one, map_mul, ihA, ihB, Proposition.eval_imp_bool]
    by_cases hA : A.eval σ = true <;> by_cases hB : B.eval σ = true <;> simp [hA, hB]

/-- Pointwise Boolean-cube evaluation of `Proposition.falsityPoly`. -/
theorem Proposition.eval_falsityPoly (σ : V → Bool) (φ : Proposition V) :
    MvPolynomial.eval (bitPoint σ) (φ.falsityPoly R) = if φ.eval σ then 0 else 1 := by
  rw [falsityPoly, map_sub, map_one, eval_truthPoly]
  cases φ.eval σ <;> simp

/-- `aeval ρ (φ.truthPoly R)` depends only on the values of `ρ` at atoms in `φ.atoms`. -/
theorem Proposition.aeval_truthPoly_congr {ρ₁ ρ₂ : V → MvPolynomial V R} {φ : Proposition V}
    (h : ∀ v ∈ φ.atoms, ρ₁ v = ρ₂ v) :
    aeval ρ₁ (φ.truthPoly R) = aeval ρ₂ (φ.truthPoly R) := by
  induction φ with
  | atom v =>
    simp only [truthPoly, aeval_X]
    exact h v List.mem_cons_self
  | falsum => simp [truthPoly]
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    simp only [truthPoly, map_sub, map_one, map_mul]
    rw [ihA fun v hv => h v (List.mem_append_left _ hv),
      ihB fun v hv => h v (List.mem_append_right _ hv)]

/-- `aeval ρ (φ.falsityPoly R)` depends only on the values of `ρ` at atoms in `φ.atoms`. -/
theorem Proposition.aeval_falsityPoly_congr {ρ₁ ρ₂ : V → MvPolynomial V R} {φ : Proposition V}
    (h : ∀ v ∈ φ.atoms, ρ₁ v = ρ₂ v) :
    aeval ρ₁ (φ.falsityPoly R) = aeval ρ₂ (φ.falsityPoly R) := by
  simp only [falsityPoly, map_sub, map_one, aeval_truthPoly_congr h]

private theorem truthPoly_negFormula (l : Literal V) :
    l.negFormula.truthPoly R = 1 - l.truthPoly R := by
  obtain ⟨v, b⟩ := l
  cases b <;> simp [Literal.negFormula, Literal.truthPoly]

private theorem falsityPoly_imps_negFormula_bot (Δ : List (Literal V)) :
    (Frege.Formula.imps (Δ.map Literal.negFormula) ⊥).falsityPoly R =
      Clause.toBoolPoly R Δ := by
  induction Δ with
  | nil => simp [Clause.toBoolPoly]
  | cons l Δ ih =>
    rw [List.map_cons, Frege.Formula.imps_cons, Clause.toBoolPoly_cons, ← ih]
    change 1 - (1 - l.negFormula.truthPoly R *
      (1 - (Frege.Formula.imps (Δ.map Literal.negFormula) ⊥).truthPoly R)) =
      (1 - l.truthPoly R) * (1 - (Frege.Formula.imps (Δ.map Literal.negFormula) ⊥).truthPoly R)
    rw [truthPoly_negFormula]
    ring

/-- **Exact clause translation compatibility**: the falsity polynomial of `c.toFormula`
(`Frege/Resolution`) equals `Clause.toBoolPoly R c.dedup` (`Algebraic/CNF/Boolean`). -/
theorem Clause.falsityPoly_toFormula [DecidableEq V] (c : Clause V) :
    c.toFormula.falsityPoly R = Clause.toBoolPoly R c.dedup :=
  falsityPoly_imps_negFormula_bot c.dedup

/-- For a duplicate-free clause `c`, `c.toFormula.falsityPoly R = c.toBoolPoly R`. -/
theorem Clause.falsityPoly_toFormula_of_nodup [DecidableEq V] {c : Clause V} (hc : c.Nodup) :
    c.toFormula.falsityPoly R = c.toBoolPoly R := by
  rw [Clause.falsityPoly_toFormula, hc.dedup]

end Cslib.Logic.PL
