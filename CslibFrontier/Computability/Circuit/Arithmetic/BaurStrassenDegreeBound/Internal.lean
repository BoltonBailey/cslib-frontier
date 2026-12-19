/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.NonscalarCost
public import Mathlib.RingTheory.MvPolynomial.Basic

import CslibFrontier.Computability.Circuit.Program

/-!
# Shared internal helpers for `BaurStrassenDegreeBound`

Internal wire-polynomial, fiber-coefficient, and logarithmic-bound utilities shared across the
`BaurStrassenDegreeBound` submodules. Sibling modules import this file privately so these
declarations do not leak into the public API of `BaurStrassenDegreeBound`.
-/

public section

namespace Cslib.Circuits.BaurStrassenDegreeBound.Internal

open MvPolynomial

variable {K : Type*} [CommSemiring K] {n g : ℕ}

/-- The formal polynomial carried by wire `w` of an arithmetic program `p`. -/
@[expose] noncomputable def wirePoly (p : Program (arithSignature K) n g) (w : Wire n g) :
    MvPolynomial (Fin n) K :=
  p.trace (arithInterpretationWith K MvPolynomial.C) MvPolynomial.X w

/-- Pushing a gate preserves `wirePoly` on all earlier wires. -/
theorem wirePoly_gate_castSucc (p : Program (arithSignature K) n g)
    (line : Line (arithSignature K) n g) (w : Wire n g) :
    wirePoly (p.gate line) w.castSucc = wirePoly p w :=
  Program.trace_gate_castSucc p line _ _ w

/-- The polynomial carried by a newly pushed gate wire. -/
theorem wirePoly_gate_last (p : Program (arithSignature K) n g)
    (line : Line (arithSignature K) n g) :
    wirePoly (p.gate line) (.gate (Fin.last g)) =
      arithInterpretationWith K MvPolynomial.C line.op fun a => wirePoly p (line.wires a) :=
  Program.trace_gate_last p line _ _

/-- Characterization of when the newly appended gate of `p.gate line` is a nonscalar
multiplication gate. -/
theorem isNonscalarMulGate_gate_last_iff (p : Program (arithSignature K) n g)
    (line : Line (arithSignature K) n g) :
    (p.gate line).IsNonscalarMulGate (Fin.last g) ↔
      ∃ hop : line.op = .mul,
        wirePoly p (Line.mulWire line hop 0) ∉
          Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K) ∧
        wirePoly p (Line.mulWire line hop 1) ∉
          Set.range (MvPolynomial.C : K → MvPolynomial (Fin n) K) := by
  unfold Program.IsNonscalarMulGate
  rw [Program.lines_gate_last]
  simp only [Line.mapWires, Wire.Renaming.castSucc_apply, Function.comp_apply,
    Program.trace_gate_castSucc, wirePoly, Line.mulWire]

/-- If a fiber sum of monomials indexed by `α × (Fin n → ℕ)` vanishes, every coefficient in that
fiber is zero. -/
theorem fiberPoly_coeff_eq_zero {α : Type*} [DecidableEq α] {R : Type*} [CommSemiring R] {n : ℕ}
    {s : Finset (α × (Fin n → ℕ))} {coeff : α × (Fin n → ℕ) → R} {x₀ : α × (Fin n → ℕ)}
    (hx₀ : x₀ ∈ s)
    (hP : (∑ x ∈ s with x.1 = x₀.1,
      monomial (Finsupp.equivFunOnFinite.symm x.2) (coeff x)) = 0) :
    coeff x₀ = 0 := by
  have hc := congrArg (fun f : MvPolynomial (Fin n) R =>
    f.coeff (Finsupp.equivFunOnFinite.symm x₀.2)) hP
  rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum, Finset.sum_eq_single x₀] at hc
  · simpa using hc
  · intro y hy hne
    have hexp : Finsupp.equivFunOnFinite.symm y.2 ≠ Finsupp.equivFunOnFinite.symm x₀.2 :=
      fun h => hne
        (Prod.ext (Finset.mem_filter.mp hy).2 (Finsupp.equivFunOnFinite.symm.injective h))
    simp [MvPolynomial.coeff_monomial, hexp.symm]
  · intro hmem
    simp [hx₀] at hmem

/-- Converting an exponential lower bound `b ^ a ≤ 2 ^ c` to `a * Nat.log 2 b ≤ c`. -/
theorem mul_log_le_of_pow_le_two_pow {a b c : ℕ} (h : b ^ a ≤ 2 ^ c) :
    a * Nat.log 2 b ≤ c := by
  by_cases hb : b = 0
  · subst hb
    simp
  · have hpow : 2 ^ (a * Nat.log 2 b) ≤ 2 ^ c :=
      calc 2 ^ (a * Nat.log 2 b)
          = (2 ^ Nat.log 2 b) ^ a := by rw [mul_comm, pow_mul]
        _ ≤ b ^ a := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hb) a
        _ ≤ 2 ^ c := h
    exact (Nat.le_log_of_pow_le Nat.one_lt_two hpow).trans_eq (Nat.log_pow Nat.one_lt_two _)

end Cslib.Circuits.BaurStrassenDegreeBound.Internal
