/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.Dichotomy
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Tests for the exponential bound for the incidence-graph 2-CNF from either case of ports, through
an ordinary import: callers of the main theorem from each hypothesis, of the ports bound for
`δ < ε / 4`, of the no-ports bound, of the two corollaries, and of the characteristic-two
statement. -/

namespace CslibFrontierTests.IncidenceCNFDichotomy

open Filter Cslib Cslib.Circuits Cslib.Circuits.IncidenceCNF

-- The ports hypothesis over `ℚ` bounds syntactically multilinear circuits over `ℚ`.
example (h : PortsHCBound ℚ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Circuit (arithSignature ℚ) (n + n.choose 2) 1,
      A.IsSyntacticallyMultilinear → A.ComputesMultilinear (fn n) →
        (2 : ℝ) ^ (((n + n.choose 2 : ℕ) : ℝ) ^ δ) ≤ A.size :=
  exists_rpow_le_size_of_bound ℚ ℚ (.inl h)

-- A Hamiltonian cycle bound with exponent `ε` bounds every circuit with exponent `ε / 5 < ε / 4`.
example {K : Type} [Field K] [Infinite K] {ε : ℝ} (hε : 0 < ε)
    (h : ∀ᶠ m : ℕ in atTop, ∀ s : ℕ,
      Arithmetic.ComputedWithin ((Arithmetic.hcFamily K).poly m) s → (2 : ℝ) ^ ((m : ℝ) ^ ε) < s) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Circuit (arithSignature K) (n + n.choose 2) 1,
      A.ComputesMultilinear (fn n) → (2 : ℝ) ^ (((n + n.choose 2 : ℕ) : ℝ) ^ (ε / 5)) ≤ A.size :=
  rpow_le_size_of_hcBound hε h (by positivity) (by linarith)

-- The cut bound over an extension field bounds circuits over the base field.
example {F K : Type} [Field F] [Field K] [Algebra F K] (h : NoPortsCutBound K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Circuit (arithSignature F) (n + n.choose 2) 1,
      A.IsSyntacticallyMultilinear → A.ComputesMultilinear (fn n) →
        (2 : ℝ) ^ (((n + n.choose 2 : ℕ) : ℝ) ^ δ) ≤ A.size :=
  haveI := h.1
  exists_rpow_le_size_of_bound F K (.inr h)

-- The cut bound gives `c √n ≤ log (2 n) ^ (5 / 4) log (4 s + 2)`.
example {K : Type} [Field K] (h : NoPortsCutBound K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Circuit (arithSignature K) (n + n.choose 2) 1,
      A.IsSyntacticallyMultilinear → A.ComputesMultilinear (fn n) →
        c * √(n : ℝ) ≤ Real.log (2 * n) ^ (5 / 4 : ℝ) * Real.log (4 * A.size + 2) :=
  exists_mul_sqrt_le_of_noPortsCutBound h

-- Deterministic decomposable circuits, from either hypothesis.
example {K : Type} [Field K] [Infinite K] (h : PortsHCBound K ∨ NoPortsCutBound K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ c : Circuit Boolean.signature (n + n.choose 2) 1,
      c.IsDeterministicDecomposable → (∀ z, c.eval Boolean.interpretation z 0 = fn n z) →
        (2 : ℝ) ^ (((n + n.choose 2 : ℕ) : ℝ) ^ δ) ≤ 4 * c.size :=
  exists_rpow_le_size_of_isDeterministicDecomposable K h

-- Read-once parity branching programs, over a field of characteristic two.
example {K : Type} [Field K] [Infinite K] [CharP K 2] (h : PortsHCBound K ∨ NoPortsCutBound K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ {k : ℕ}
      (B : BranchingPrograms.NBP (Fin (n + n.choose 2)) Bool k), B.IsReadOnce →
        (∀ z, B.AcceptsParity z ↔ fn n z = true) →
          (2 : ℝ) ^ (((n + n.choose 2 : ℕ) : ℝ) ^ δ) ≤ 2 + 5 * B.wireCount :=
  exists_rpow_le_wireCount_of_isReadOnce K h

-- In characteristic two, either bound over the algebraic closure bounds circuits and read-once
-- parity branching programs.
example {F : Type} [Field F] [CharP F 2]
    (h : PortsHCBound (AlgebraicClosure F) ∨ NoPortsCutBound (AlgebraicClosure F)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ A : Circuit (arithSignature F) (n + n.choose 2) 1,
      A.IsSyntacticallyMultilinear → A.ComputesMultilinear (fn n) →
        (2 : ℝ) ^ (((n + n.choose 2 : ℕ) : ℝ) ^ δ) ≤ A.size := by
  obtain ⟨δ, hδ, h⟩ := exists_rpow_le_of_charTwo F (AlgebraicClosure F) h
  exact ⟨δ, hδ, h.mono fun _ hn => hn.1⟩

-- Over any infinite extension of a field of characteristic two, either bound gives both
-- conclusions with one exponent.
example {F K : Type} [Field F] [CharP F 2] [Field K] [Algebra F K] [Infinite K]
    (h : PortsHCBound K ∨ NoPortsCutBound K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      (∀ A : Circuit (arithSignature F) (n + n.choose 2) 1, A.IsSyntacticallyMultilinear →
        A.ComputesMultilinear (fn n) →
          (2 : ℝ) ^ (((n + n.choose 2 : ℕ) : ℝ) ^ δ) ≤ A.size) ∧
      ∀ {k : ℕ} (B : BranchingPrograms.NBP (Fin (n + n.choose 2)) Bool k), B.IsReadOnce →
        (∀ z, B.AcceptsParity z ↔ fn n z = true) →
          (2 : ℝ) ^ (((n + n.choose 2 : ℕ) : ℝ) ^ δ) ≤ 2 + 5 * B.wireCount :=
  exists_rpow_le_of_charTwo F K h

end CslibFrontierTests.IncidenceCNFDichotomy
