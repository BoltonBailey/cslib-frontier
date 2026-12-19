/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Init
import CslibFrontier.Foundations.FieldTheory.Finite.FiniteType
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.TrinomialWord
import Mathlib.RingTheory.Jacobson.Ring

set_option linter.privateModule false

/-!
# Polynomial-time arithmetic for trinomial reductions

Exercises `clmulWord`, `reduceTrinomialWord`, `trinomialMul`, `trinomialHornerWord`, and their
correctness, width-bound, and polynomial-time certificates on concrete trinomial instances.
-/

namespace CslibFrontierTests.Foundations.FieldTheory.Finite.TrinomialWord

open Cslib Turing.MultiTapeTM

/-- `clmulWord` computes carryless multiplication and agrees with `Cslib.clmul`. -/
example : clmulWord 3 3 = 5 ∧ clmulWord 3 3 = clmul 3 3 :=
  ⟨by decide, clmulWord_eq_clmul 3 3⟩

/-- `reduceTrinomialWord` reduces 4-limb words below `2 ^ (2 * r)` and matches
`reduceTrinomialCode`. -/
example :
    reduceTrinomialWord 3 2181 = 19 ∧
      reduceTrinomialWord (3 ^ 1) 2181 = reduceTrinomialCode 1 2181 ∧
      reduceTrinomialWord 3 2181 < 2 ^ (2 * 3) :=
  ⟨by decide, reduceTrinomialWord_eq 1 2181, reduceTrinomialWord_lt 3 (by decide)⟩

/-- `trinomialMul` masks inputs, stays below `2 ^ (2 * r)`, and computes field multiplication in
`TrinomialField`. -/
example :
    trinomialMul 1 3 3 = 2 ∧
      trinomialMul (3 ^ 0) 3 3 = reduceTrinomialCode 0 (clmul 3 3) ∧
      trinomialMul 1 7 7 < 2 ^ (2 * 1) :=
  ⟨by decide, trinomialMul_three_pow (t := 0) (by decide) (by decide), trinomialMul_lt 1 7 7⟩

/-- `trinomialMul (3 ^ t)` corresponds to multiplication in `TrinomialField t` under `equivFin`. -/
example (t : ℕ) (x y : TrinomialField t) :
    trinomialMul (3 ^ t) (TrinomialField.equivFin t x).val (TrinomialField.equivFin t y).val =
      (TrinomialField.equivFin t (x * y)).val :=
  trinomialMul_equivFin t x y

/-- `trinomialHornerWord` stays below `2 ^ (2 * r)` and matches `trinomialHorner` on bounded
inputs. -/
example :
    trinomialHornerWord (3 ^ 1) [1, 2] 3 = Cslib.Probability.trinomialHorner 1 [1, 2] 3 ∧
      trinomialHornerWord 3 [100, 200] 999 < 2 ^ (2 * 3) :=
  ⟨trinomialHornerWord_eq 1 [1, 2] 3
      (by
        intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> decide)
      (by decide),
    trinomialHornerWord_lt 3 [100, 200] 999⟩

/-- All `ComputableInPolyTime` certificates for trinomial word arithmetic are inhabited. -/
example :
    Nonempty (ComputableInPolyTime (fun p : ℕ × ℕ => clmulWord p.1 p.2)
      (encProd encNat encNat) encNat) ∧
    Nonempty (ComputableInPolyTime (fun p : ℕ × ℕ => reduceTrinomialWord p.1 p.2)
      (encProd encUnary encNat) encNat) ∧
    Nonempty (ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => trinomialMul p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encNat encNat)) encNat) ∧
    Nonempty (ComputableInPolyTime (fun p : ℕ × List ℕ × ℕ => trinomialHornerWord p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd (encList encNat) encNat)) encNat) ∧
    Nonempty (ComputableInPolyTime (fun B : ℕ => 3 ^ Cslib.Probability.trinomialStepAux B)
      encUnary encUnary) ∧
    Nonempty (ComputableInPolyTime (fun p : ℕ × ℕ × List Bool =>
        Cslib.Probability.bitListToCodes p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encBits)) (encList encNat)) :=
  ⟨⟨computableInPolyTime_clmulWord⟩, ⟨computableInPolyTime_reduceTrinomialWord⟩,
    ⟨computableInPolyTime_trinomialMul⟩, ⟨computableInPolyTime_trinomialHornerWord⟩,
    ⟨computableInPolyTime_threePow_trinomialStepAux⟩, ⟨computableInPolyTime_bitListToCodes⟩⟩

end CslibFrontierTests.Foundations.FieldTheory.Finite.TrinomialWord

/-! ## Consolidated tests from `FieldTheory/Finite/FiniteType.lean` -/

namespace CslibFrontierTests.Foundations.FieldTheory.Finite.FiniteType

/-! ### No leaked global `IsJacobsonRing ℤ` instance -/

example : True := by
  fail_if_success
    have : IsJacobsonRing ℤ := inferInstance
  trivial

end CslibFrontierTests.Foundations.FieldTheory.Finite.FiniteType
