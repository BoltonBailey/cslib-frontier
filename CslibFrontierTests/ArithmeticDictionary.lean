/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module

public import CslibFrontier.Computability.Circuit.Arithmetic.Dictionary
public import CslibFrontier.Computability.Circuit.Boolean.DeterministicDecomposableArithmetic
public import Mathlib.Data.Fintype.Pi

/-! A concrete `module` client for the dictionary lemma (`Circuit.exists_dictionary`): the
arithmetic circuit of a d-D for the exclusive disjunction, with each input its own variable, is a
sum of products of factors of one variable each, from one dictionary, under every
specialization. -/

public section

namespace CslibFrontierTests.ArithmeticDictionary

open Cslib.Circuits MvPolynomial

/-- `(x 0 ∧ ¬x 1) ∨ (¬x 0 ∧ x 1)` as a d-D. -/
def xorCircuit : Circuit Boolean.signature 2 1 where
  program := (Program.empty : Program Boolean.signature 2 0)
    |>.gate ⟨Boolean.Op.not, ![Wire.input 0]⟩
    |>.gate ⟨Boolean.Op.not, ![Wire.input 1]⟩
    |>.gate ⟨Boolean.Op.and, ![Wire.input 0, Wire.gate 1]⟩
    |>.gate ⟨Boolean.Op.and, ![Wire.gate 0, Wire.input 1]⟩
    |>.gate ⟨Boolean.Op.or, ![Wire.gate 2, Wire.gate 3]⟩
  outputs := fun _ => Wire.gate 4

theorem xorCircuit_isDD : xorCircuit.IsDeterministicDecomposable := by
  decide

/-- With input `i` carrying the variable `i` and factors of one variable (`t = 1`), every term is
a product of one factor in each variable. -/
example : ∃ (d : ℕ) (A : Fin d → Finset (Fin 2)) (L : ℕ) (term : Fin L → Finset (Fin d)),
    d ≤ (2 + (xorCircuit.arithmetize ℤ).size) * ((xorCircuit.arithmetize ℤ).size + 1) + 2 ∧
    L ≤ (2 * (xorCircuit.arithmetize ℤ).size + 2) ^ 4 ∧
    (∀ f, (A f).card = 1) ∧
    (∀ ℓ, (↑(term ℓ) : Set (Fin d)).PairwiseDisjoint A ∧ (term ℓ).biUnion A = Finset.univ) ∧
    ∀ (φ : ℤ → ℤ) (ρ : Fin 2 → MvPolynomial (Fin 2) ℤ), (∀ i, (ρ i).vars ⊆ {i}) →
      (∀ i, ρ i ∈ restrictDegree (Fin 2) ℤ 1) →
      ∃ (P : Fin d → MvPolynomial (Fin 2) ℤ) (coef : Fin L → ℤ), (∀ f, (P f).vars ⊆ A f) ∧
        (xorCircuit.arithmetize ℤ).eval (arithInterpretationWith ℤ (C ∘ φ)) ρ 0 =
          ∑ ℓ, C (coef ℓ) * ∏ f ∈ term ℓ, P f := by
  obtain ⟨d, A, L, term, hd, hL, hA, hterm, h⟩ :=
    (xorCircuit.arithmetize ℤ).exists_dictionary
      xorCircuit_isDD.isDecomposableAt_arithmetize (fun i => {i})
      (fun _ _ hij => Finset.disjoint_singleton.mpr hij) Nat.one_pos (fun _ => by simp)
  refine ⟨d, A, L, term, by simpa using hd, by simpa using hL, fun f => ?_, hterm, h ℤ⟩
  have := hA f
  have := this.1.card_pos
  omega

end CslibFrontierTests.ArithmeticDictionary
