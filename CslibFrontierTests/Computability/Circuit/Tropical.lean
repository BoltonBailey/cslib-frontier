/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

import CslibFrontier.Computability.Circuit.Tropical

/-!
# Ordinary-Import Tests for Tropical Polynomials and Circuits

Exercises `(max, +)` and `(min, +)` evaluation of `TropPoly` on concrete inputs, witnessing
strict separation between `eval` (`max`) and `evalMin` (`min`), and exercises both
`TropCircuit.balanced_rect_decomp` and `TropCircuit.degreeBalanced_rect_decomp` on a concrete
3-gate multilinear homogeneous degree-2 tropical circuit.
-/

open Cslib.Circuits.Tropical

namespace CslibFrontierTests.Computability.Circuit.Tropical

/-- On `v = (1, 3)`, `x₀ ⊕ x₁` evaluates to `max 1 3 = 3` in `(max, +)` and `min 1 3 = 1` in
`(min, +)`, while `x₀ ⊗ x₁` evaluates to `1 + 3 = 4` in both. -/
example :
    let p : TropPoly (Fin 2) := .add (.var 0) (.var 1)
    let q : TropPoly (Fin 2) := .mul (.var 0) (.var 1)
    let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 3
    p.eval v = 3 ∧ p.evalMin v = 1 ∧ q.eval v = 4 ∧ q.evalMin v = 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [TropPoly.eval, TropPoly.evalMin] <;> norm_num

/-- A 3-gate tropical circuit (`var 0`, `var 1`, `plusGate 0 1`) calculating the multilinear
homogeneous degree-2 polynomial `x₀ ⊗ x₁`. -/
private def prodCircuit : TropCircuit (Fin 2) where
  size := 3
  size_pos := Nat.zero_lt_succ 2
  gates
    | ⟨0, _⟩ => .var 0
    | ⟨1, _⟩ => .var 1
    | ⟨2, _⟩ => .plusGate ⟨0, Nat.zero_lt_succ 2⟩ ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
        (Nat.zero_lt_two) (Nat.one_lt_two)
  output := ⟨2, Nat.lt_succ_self 2⟩

private def prodPoly : TropPoly (Fin 2) := .mul (.var 0) (.var 1)

private theorem prodCircuit_calculates : prodCircuit.Calculates prodPoly := by
  intro v
  have h0 : prodCircuit.belowPoly ⟨0, Nat.zero_lt_succ 2⟩ = .var 0 :=
    TropCircuit.belowPoly_var rfl
  have h1 : prodCircuit.belowPoly ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ = .var 1 :=
    TropCircuit.belowPoly_var rfl
  have h2 : prodCircuit.belowPoly ⟨2, Nat.lt_succ_self 2⟩ =
      .mul (prodCircuit.belowPoly ⟨0, Nat.zero_lt_succ 2⟩)
        (prodCircuit.belowPoly ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩) :=
    TropCircuit.belowPoly_plus rfl
  change (prodCircuit.belowPoly ⟨2, Nat.lt_succ_self 2⟩).eval v = prodPoly.eval v
  rw [h2, h0, h1]
  rfl

private theorem prodPoly_isMultilinear : prodPoly.IsMultilinear := by
  intro m hm x
  simp only [prodPoly, TropPoly.monomialSet, Finset.image₂_singleton, Finset.mem_singleton] at hm
  subst hm
  match x with
  | ⟨0, _⟩ => simp
  | ⟨1, _⟩ => simp

private theorem prodPoly_deg_eq_two : ∀ m ∈ prodPoly.monomialSet, monomialDeg m = 2 := by
  intro m hm
  simp only [prodPoly, TropPoly.monomialSet, Finset.image₂_singleton, Finset.mem_singleton] at hm
  subst hm
  rw [monomialDeg_add, monomialDeg_single, monomialDeg_single]

/-- Both `balanced_rect_decomp` (on `X = Finset.univ`) and `degreeBalanced_rect_decomp` (at
`D = 2`) produce a non-trivial rectangle cover of `x₀ ⊗ x₁` of size at most `3`. -/
example :
    (∃ (r : ℕ) (_ : r ≤ prodCircuit.size) (g h : Fin r → Finset (TropMonomial (Fin 2))),
      prodPoly.monomialSet = Finset.univ.biUnion (fun i => monomialFinsetMul (g i) (h i)) ∧
      ∀ i, (monomialFinsetSup (g i) ∩ Finset.univ).card ≤ 1 ∧
           (monomialFinsetSup (h i) ∩ Finset.univ).card ≤ 1) ∧
    (∃ (r : ℕ) (_ : r ≤ prodCircuit.size) (g h : Fin r → Finset (TropMonomial (Fin 2))),
      prodPoly.monomialSet = Finset.univ.biUnion (fun i => monomialFinsetMul (g i) (h i)) ∧
      ∀ i, (∀ a ∈ g i, 2 ≤ 3 * monomialDeg a ∧ 3 * monomialDeg a ≤ 4) ∧
           (∀ b ∈ h i, 2 ≤ 3 * monomialDeg b ∧ 3 * monomialDeg b ≤ 4)) := by
  refine ⟨?_, ?_⟩
  · simpa using TropCircuit.balanced_rect_decomp (X := Finset.univ)
      prodCircuit_calculates prodPoly_isMultilinear (by decide)
  · simpa using TropCircuit.degreeBalanced_rect_decomp (D := 2)
      prodCircuit_calculates prodPoly_isMultilinear prodPoly_deg_eq_two (by decide)

end CslibFrontierTests.Computability.Circuit.Tropical
