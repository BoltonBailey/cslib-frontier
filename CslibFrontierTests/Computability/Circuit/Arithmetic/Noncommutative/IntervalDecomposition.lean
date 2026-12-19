/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth, Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth, Swarat Chaudhuri
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.CirclePricing
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.DetPermLowerBound
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.HigmanTrick
import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.IntervalDecomposition
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.TwoCases.Basic
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.OfWirePrice
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for Noncommutative Interval Decomposition, Formula Lower Bounds, and Higman's Trick
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.Noncommutative.IntervalDecomposition

open Cslib.Circuits Cslib.Circuits.Arithmetic FreeAlgebra

/-! ### `BalancedInterval` cardinality and boundary sharpness -/

/-- Exact counts at `d = 4` (`3 ≤ 4`) and `d = 6` (`7 ≤ 9`), plus the `d = 5` boundary showing
`card (BalancedInterval 5) = 7 > 5 ^ 2 / 4 = 6`. -/
example :
    Fintype.card (BalancedInterval 4) = 3 ∧
    Fintype.card (BalancedInterval 6) = 7 ∧
    Fintype.card (BalancedInterval 5) = 7 := by
  simp only [BalancedInterval.card_eq_sum]
  decide

/-! ### Concrete `N = 2` circuits for `noncommPermanent` and `cayleyDeterminant` -/

private def perm2Circuit (K : Type*) : Circuit (arithSignature K) 4 1 :=
  let p0 : Program (arithSignature K) 4 1 := Program.empty.gate ⟨.mul, ![.input 0, .input 3]⟩
  let p1 : Program (arithSignature K) 4 2 := p0.gate ⟨.mul, ![.input 1, .input 2]⟩
  let p2 : Program (arithSignature K) 4 3 := p1.gate ⟨.add, ![.gate 0, .gate 1]⟩
  ⟨p2, fun _ => .gate 2⟩

private theorem perm2Circuit_mulCost (K : Type*) :
    (perm2Circuit K).program.cost ArithOp.mulCost = 2 := by
  rfl

private theorem perm2Circuit_noncommPolynomial (K : Type*) [CommSemiring K] :
    (perm2Circuit K).noncommPolynomial 0 = noncommPermanent K 2 := by
  have hL : (perm2Circuit K).noncommPolynomial 0 =
      ι K 0 * ι K 3 + ι K 1 * ι K 2 := by
    rw [Circuit.noncommPolynomial_eq_eval]
    let p0 : Program (arithSignature K) 4 1 := Program.empty.gate ⟨.mul, ![.input 0, .input 3]⟩
    let p1 : Program (arithSignature K) 4 2 := p0.gate ⟨.mul, ![.input 1, .input 2]⟩
    let p2 : Program (arithSignature K) 4 3 := p1.gate ⟨.add, ![.gate 0, .gate 1]⟩
    let I := arithInterpretationWith K (algebraMap K (FreeAlgebra K (Fin 4)))
    have hp0 : p0.eval I (ι K) 0 = ι K 0 * ι K 3 := by
      change p0.eval I (ι K) (Fin.last 0) = _
      rw [Program.eval_gate_last]
      simp [Line.eval, I]
    have hp1 : p1.eval I (ι K) 1 = ι K 1 * ι K 2 := by
      change p1.eval I (ι K) (Fin.last 1) = _
      rw [Program.eval_gate_last]
      simp [Line.eval, I]
    change p2.eval I (ι K) (Fin.last 2) = _
    rw [Program.eval_gate_last, Line.eval]
    change p1.eval I (ι K) (Fin.castSucc 0) + p1.eval I (ι K) 1 = _
    rw [Program.eval_gate_castSucc, hp0, hp1]
  have hR : noncommPermanent K 2 = ι K 0 * ι K 3 + ι K 1 * ι K 2 := by
    rw [noncommPermanent]
    have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    rw [hperm, Finset.sum_pair (by decide)]
    simp [FreeMonoid.ofFn, List.ofFn_succ, finProdFinEquiv]
  rw [hL, hR]

private def cayley2Circuit (K : Type*) [Neg K] [One K] : Circuit (arithSignature K) 4 1 :=
  let p0 : Program (arithSignature K) 4 1 := Program.empty.gate ⟨.mul, ![.input 0, .input 3]⟩
  let p1 : Program (arithSignature K) 4 2 := p0.gate ⟨.mul, ![.input 1, .input 2]⟩
  let p2 : Program (arithSignature K) 4 3 := p1.gate ⟨.const (-1), Fin.elim0⟩
  let p3 : Program (arithSignature K) 4 4 := p2.gate ⟨.mul, ![.gate 2, .gate 1]⟩
  let p4 : Program (arithSignature K) 4 5 := p3.gate ⟨.add, ![.gate 0, .gate 3]⟩
  ⟨p4, fun _ => .gate 4⟩

private theorem cayley2Circuit_noncommPolynomial (K : Type*) [CommRing K] :
    (cayley2Circuit K).noncommPolynomial 0 = cayleyDeterminant K 2 := by
  have hL : (cayley2Circuit K).noncommPolynomial 0 =
      ι K 0 * ι K 3 - ι K 1 * ι K 2 := by
    rw [Circuit.noncommPolynomial_eq_eval]
    simp only [Circuit.eval, cayley2Circuit, Program.trace]
    let p0 : Program (arithSignature K) 4 1 := Program.empty.gate ⟨.mul, ![.input 0, .input 3]⟩
    let p1 : Program (arithSignature K) 4 2 := p0.gate ⟨.mul, ![.input 1, .input 2]⟩
    let p2 : Program (arithSignature K) 4 3 := p1.gate ⟨.const (-1), Fin.elim0⟩
    let p3 : Program (arithSignature K) 4 4 := p2.gate ⟨.mul, ![.gate 2, .gate 1]⟩
    let p4 : Program (arithSignature K) 4 5 := p3.gate ⟨.add, ![.gate 0, .gate 3]⟩
    let I := arithInterpretationWith K (algebraMap K (FreeAlgebra K (Fin 4)))
    have hp0 : p0.eval I (ι K) 0 = ι K 0 * ι K 3 := by
      change p0.eval I (ι K) (Fin.last 0) = _
      rw [Program.eval_gate_last]
      simp [Line.eval, I]
    have hp1 : p1.eval I (ι K) 1 = ι K 1 * ι K 2 := by
      change p1.eval I (ι K) (Fin.last 1) = _
      rw [Program.eval_gate_last]
      simp [Line.eval, I]
    have hp2 : p2.eval I (ι K) 2 = -1 := by
      change p2.eval I (ι K) (Fin.last 2) = _
      rw [Program.eval_gate_last]
      simp [Line.eval, I]
    have hp3_0 : p3.eval I (ι K) 0 = ι K 0 * ι K 3 := by
      change p3.eval I (ι K) (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last 0)))) = _
      simp only [p3, p2, p1, Program.eval_gate_castSucc]
      exact hp0
    have hp3_3 : p3.eval I (ι K) 3 = -(ι K 1 * ι K 2) := by
      change p3.eval I (ι K) (Fin.last 3) = _
      rw [Program.eval_gate_last, Line.eval]
      change p2.eval I (ι K) 2 * p2.eval I (ι K) (Fin.castSucc 1) = _
      rw [hp2, Program.eval_gate_castSucc, hp1, neg_one_mul]
    change p4.eval I (ι K) (Fin.last 4) = _
    rw [Program.eval_gate_last, Line.eval]
    change p3.eval I (ι K) 0 + p3.eval I (ι K) 3 = _
    rw [hp3_0, hp3_3, sub_eq_add_neg]
  have hR : cayleyDeterminant K 2 = ι K 0 * ι K 3 - ι K 1 * ι K 2 := by
    rw [cayleyDeterminant]
    have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    rw [hperm, Finset.sum_pair (by decide)]
    simp [FreeMonoid.ofFn, List.ofFn_succ, finProdFinEquiv, sub_eq_add_neg]
  rw [hL, hR]

/-- Concrete separation: `cayleyDeterminant ℤ 2 ≠ noncommPermanent ℤ 2` (evaluating at all `1`s
gives `0 ≠ 2`). -/
example : cayleyDeterminant ℤ 2 ≠ noncommPermanent ℤ 2 := by
  intro h
  have hval := congrArg (FreeAlgebra.lift ℤ (fun _ : Fin 4 => (1 : ℤ))) h
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  simp only [cayleyDeterminant, noncommPermanent, hperm,
    Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1),
    FreeMonoid.ofFn, List.ofFn_succ, List.ofFn_zero, FreeMonoid.ofList_cons, FreeMonoid.ofList_nil,
    map_mul, map_one, FreeMonoid.lift_eval_of, mul_one, Units.val_one, one_zsmul] at hval
  have hsign : (Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℤ) = -1 := by decide
  rw [hsign] at hval
  norm_num at hval

/-! ### Concrete circuit reduction & HWY decomposition witnesses -/

/-- `noncommPermanent ℚ 2` specializes via 2 extra gates to `doubled ℚ (Fin 2) 1`. -/
example :
    ∃ c' : Circuit (arithSignature ℚ) 2 1,
      c'.noncommPolynomial 0 = doubled ℚ (Fin 2) 1 ∧ c'.size = 5 :=
  exists_doubled_circuit_of_noncommPermanent (m := 1) (N := 2) (by decide)
    (perm2Circuit ℚ) (perm2Circuit_noncommPolynomial ℚ)

/-- `cayleyDeterminant` specializes to `doubled` over both `ℚ` and `ZMod 2`. -/
example :
    (∃ c' : Circuit (arithSignature ℚ) 2 1,
      c'.noncommPolynomial 0 = doubled ℚ (Fin 2) 1 ∧ c'.size = 10) ∧
    (∃ c' : Circuit (arithSignature (ZMod 2)) 2 1,
      c'.noncommPolynomial 0 = doubled (ZMod 2) (Fin 2) 1 ∧ c'.size = 10) :=
  ⟨exists_doubled_circuit_of_cayleyDeterminant (m := 1) (N := 2) (by decide)
      (cayley2Circuit ℚ) (cayley2Circuit_noncommPolynomial ℚ),
   exists_doubled_circuit_of_cayleyDeterminant (m := 1) (N := 2) (by decide)
      (cayley2Circuit (ZMod 2)) (cayley2Circuit_noncommPolynomial (ZMod 2))⟩

/-- Boundary case `m = 0, N = 0`: both `cayleyDeterminant ℚ 0` and `doubled ℚ (Fin 2) 0` equal
`1`, and `lift_detProjEntry_cayleyDeterminant` agrees with this. -/
example :
    cayleyDeterminant ℚ 0 = 1 ∧
    doubled ℚ (Fin 2) 0 = 1 ∧
    FreeAlgebra.lift ℚ (detProjEntry ℚ 0 0 (by decide)) (cayleyDeterminant ℚ 0) =
      doubled ℚ (Fin 2) 0 := by
  have hdet : cayleyDeterminant ℚ 0 = 1 := by simp [cayleyDeterminant]
  have hlift := lift_detProjEntry_cayleyDeterminant ℚ (m := 0) (N := 0) (by decide)
  have hdbl : doubled ℚ (Fin 2) 0 = 1 := by
    rw [← hlift, hdet, map_one]
  exact ⟨hdet, hdbl, hlift⟩

/-- Non-vacuous HWY interval decomposition on `perm2Circuit ℚ` at `d = 3` (multiplication cost
`2`). -/
example :
    ∃ T : BalancedInterval 3 → Cslib.PartyTensor ℚ (Fin 3),
      (∀ I j, Fintype.card ((T I).Index j) = 4) ∧
      (noncommWordTensor ℚ ((perm2Circuit ℚ).noncommPolynomial 0) 3).CoveredBy T ∧
      ∀ I : BalancedInterval 3,
        ∃ α β : Fin 2 → (∀ j, (T I).Index j) → ℚ,
          (∀ r w w', (∀ j, I.mem j → w j = w' j) → α r w = α r w') ∧
          (∀ r w w', (∀ j, ¬ I.mem j → w j = w' j) → β r w = β r w') ∧
          ∀ w, (T I).entry w = ∑ r, α r w * β r w := by
  have h := exists_interval_decomposition_of_circuit (d := 3) (by decide) (perm2Circuit ℚ)
  rwa [perm2Circuit_mulCost] at h

/-- Multiplication-free (`cost = 0`) boundary witness: `exists_interval_decomposition_of_circuit`
gives exact rank `0` (`Fin 0`), so every slice tensor vanishes identically. -/
example :
    let c : Circuit (arithSignature ℚ) 2 1 :=
      ⟨Program.empty.gate ⟨.add, ![.input 0, .input 1]⟩, fun _ => .gate 0⟩
    c.program.cost ArithOp.mulCost = 0 ∧
    ∃ T : BalancedInterval 3 → Cslib.PartyTensor ℚ (Fin 3),
      (noncommWordTensor ℚ (c.noncommPolynomial 0) 3).CoveredBy T ∧
      ∀ I w, (T I).entry w = 0 := by
  intro c
  have hcost : c.program.cost ArithOp.mulCost = 0 := rfl
  obtain ⟨T, _, hcov, hrank⟩ := exists_interval_decomposition_of_circuit (d := 3) (by decide) c
  refine ⟨hcost, T, hcov, fun I w => ?_⟩
  obtain ⟨α, β, _, _, hentry⟩ := hrank I
  rw [hentry]
  have hfin : (Finset.univ : Finset (Fin (c.program.cost ArithOp.mulCost))) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro r
    exact absurd (lt_of_lt_of_eq r.isLt hcost) (Nat.not_lt_zero _)
  rw [hfin, Finset.sum_empty]

end CslibFrontierTests.Computability.Circuit.Arithmetic.Noncommutative.IntervalDecomposition

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.Noncommutative.DetPermLowerBound

open Cslib.Circuits Cslib.Circuits.Arithmetic Cslib.BranchingPrograms FreeAlgebra

/-- Concrete `n = 1` sharpness: the single-variable formula `.input 0` computes
`noncommPermanent ℚ 1` and meets `2 ^ 1 = F.leafSize + 1 = F.size + 2`. -/
theorem test_perm1_formula_sharp :
    let F : Formula (arithSignature ℚ) (1 * 1) := .input 0
    F.noncommPolynomial = noncommPermanent ℚ 1 ∧
      F.leafSize = 1 ∧ F.size = 0 ∧ 2 ^ 1 ≤ F.leafSize + 1 := by
  intro F
  have hpoly : F.noncommPolynomial = noncommPermanent ℚ 1 := by
    rw [Formula.noncommPolynomial_input, noncommPermanent]
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by decide
    rw [huniv, Finset.sum_singleton]
    simp [FreeMonoid.ofFn, permWord, finProdFinEquiv]
  exact ⟨hpoly, rfl, rfl,
    F.two_pow_le_leafSize_add_one_of_weaklyEquivalent (hpoly ▸ WeaklyEquivalent.refl _)⟩

/-- Concrete `n = 2` formula `(x₀ * x₃) + (x₁ * x₂)` computing `noncommPermanent ℚ 2`, paired with
free-constants compilation to a general ABP of size `4 ≤ s ≤ 5`. -/
theorem test_perm2_formula_and_compilation :
    ∃ (F : Formula (arithSignature ℚ) (2 * 2)) (s : ℕ)
      (P : LabelledBP (NoncommAffineForm ℚ (Fin (2 * 2))) s),
      F.noncommPolynomial = noncommPermanent ℚ 2 ∧
      P.value NoncommAffineForm.value = noncommPermanent ℚ 2 ∧
      4 ≤ s ∧ s ≤ 5 := by
  let F : Formula (arithSignature ℚ) (2 * 2) :=
    .gate₂ .add rfl
      (.gate₂ .mul rfl (.input 0) (.input 3))
      (.gate₂ .mul rfl (.input 1) (.input 2))
  have hF : F.noncommPolynomial = noncommPermanent ℚ 2 := by
    have hL : F.noncommPolynomial = ι ℚ 0 * ι ℚ 3 + ι ℚ 1 * ι ℚ 2 := by
      simp [F, Formula.gate₂]
    have hR : noncommPermanent ℚ 2 = ι ℚ 0 * ι ℚ 3 + ι ℚ 1 * ι ℚ 2 := by
      rw [noncommPermanent]
      have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
      rw [huniv, Finset.sum_pair (by decide)]
      simp [FreeMonoid.ofFn, permWord, List.ofFn_succ, finProdFinEquiv]
    rw [hL, hR]
  have hleaf : F.leafSize = 4 := by decide
  obtain ⟨s, P, hP, _, hle⟩ := F.exists_labelledBP_of_leafSize
  rw [hF] at hP
  have hlb := LabelledBP.two_pow_le_of_weaklyEquivalent P (hP ▸ WeaklyEquivalent.refl _)
  exact ⟨F, s, P, hF, hP, hlb, by omega⟩

end CslibFrontierTests.Computability.Circuit.Arithmetic.Noncommutative.DetPermLowerBound

namespace CslibFrontierTests.HigmanTrick

open Cslib.Circuits Cslib.Circuits.Arithmetic.Noncommutative.Higman

/-- The variable `xᵢ`. -/
abbrev var (i : Fin 3) : Formula (arithSignature ℤ) 3 := .input i

/-- The sum `F + G`. -/
abbrev addF (F G : Formula (arithSignature ℤ) 3) : Formula (arithSignature ℤ) 3 :=
  .gate (σ := arithSignature ℤ) .add ![F, G]

/-- The product `F * G`. -/
abbrev mulF (F G : Formula (arithSignature ℤ) 3) : Formula (arithSignature ℤ) 3 :=
  .gate (σ := arithSignature ℤ) .mul ![F, G]

/-- The constant `c`. -/
abbrev constF (c : ℤ) : Formula (arithSignature ℤ) 3 :=
  .gate (σ := arithSignature ℤ) (.const c) Fin.elim0

/-- The worked example `[[1, x₀], [x₁, x₂ + x₀ x₁]]`. -/
abbrev example2 : Matrix (Fin 2) (Fin 2) (Formula (arithSignature ℤ) 3) :=
  !![constF 1, var 0; var 1, addF (var 2) (mulF (var 0) (var 1))]

/-- Three non-commuting `2 × 2` integer matrices (`e₁₂ * e₂₁ ≠ e₂₁ * e₁₂`). -/
abbrev noncommMatPoint : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ :=
  ![!![0, 1; 0, 0], !![0, 0; 1, 0], !![1, 0; 0, 0]]

/-- The worked example has exactly one multiplication gate. -/
theorem test_mulCount_example : mulCount example2 = 1 := by
  simp [mulCount, Fin.sum_univ_two, ArithOp.mulCost]

/-- The effective Higman's trick on the worked example: a single integer pencil `(A₀, A)` works
uniformly for both the free algebra `FreeAlgebra ℤ (Fin 3)` and non-commuting `2 × 2` integer
matrices. -/
theorem test_higman_example :
    ∃ (A₀ : Matrix (Fin (2 + mulCount example2)) (Fin (2 + mulCount example2)) ℤ)
      (A : Fin 3 → Matrix (Fin (2 + mulCount example2)) (Fin (2 + mulCount example2)) ℤ),
      (∀ e f, |A₀ e f| ≤ ((5 * max 1 1 : ℕ) : ℤ)) ∧
      (∀ i e f, |A i e f| ≤ ((5 * max 1 1 : ℕ) : ℤ)) ∧
      (∃ (P Q : Matrix (Fin (2 + mulCount example2)) (Fin (2 + mulCount example2))
          (FreeAlgebra ℤ (Fin 3))),
        IsUnit P ∧ IsUnit Q ∧
        ∀ e f, (P * higmanPad (example2.map (evalZ (FreeAlgebra.ι ℤ))) (mulCount example2) * Q)
            e f =
          algebraMap ℤ _ (A₀ e f) + ∑ i, algebraMap ℤ _ (A i e f) * FreeAlgebra.ι ℤ i) ∧
      (∃ (P Q : Matrix (Fin (2 + mulCount example2)) (Fin (2 + mulCount example2))
          (Matrix (Fin 2) (Fin 2) ℤ)),
        IsUnit P ∧ IsUnit Q ∧
        ∀ e f, (P * higmanPad (example2.map (evalZ noncommMatPoint)) (mulCount example2) * Q)
            e f =
          algebraMap ℤ _ (A₀ e f) +
            ∑ i, algebraMap ℤ _ (A i e f) * noncommMatPoint i) := by
  obtain ⟨A₀, A, hA₀, hA, huniv⟩ :=
    exists_higman_linearization.{0} example2 (s := 5) (M := 1)
      (fun i j => by fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two])
      (fun i j => by fin_cases i <;> fin_cases j <;> simp [maxAbsConst, Fin.univ_succ])
  exact ⟨A₀, A, hA₀, hA, huniv (FreeAlgebra.ι ℤ), huniv noncommMatPoint⟩

/-- `x₀ + x₀` evaluates to `2 x₀`, witnessing coefficient growth beyond input constants. -/
theorem test_add_self_coefficient_two :
    evalZ (FreeAlgebra.ι ℤ) (addF (var 0) (var 0)) = 2 * FreeAlgebra.ι ℤ (0 : Fin 3) := by
  simp [evalZ, two_mul]

/-- Concrete witness instantiating `Formula.exists_linear_of_cost_eq_zero` on `x₀ + x₀ + 3`. -/
theorem test_exists_linear_of_cost_eq_zero :
    let F := addF (addF (var 0) (var 0)) (constF 3)
    ∃ c₀ : ℤ, ∃ v : Fin 3 → ℤ,
      (∀ {R : Type} [Ring R] (x : Fin 3 → R),
        evalZ x F = algebraMap ℤ R c₀ + ∑ i, algebraMap ℤ R (v i) * x i) ∧
      |c₀| ≤ (F.size * maxAbsConst F : ℕ) ∧ ∀ i, |v i| ≤ (F.leafSize : ℕ) := by
  intro F
  exact Formula.exists_linear_of_cost_eq_zero.{0} F
    (by simp [F, Fin.sum_univ_two, ArithOp.mulCost])

/-- Concrete witness instantiating `Formula.exists_eval_eq_add_mul` on `x₂ + x₀ * x₁`. -/
theorem test_exists_eval_eq_add_mul :
    let F := addF (var 2) (mulF (var 0) (var 1))
    ∃ a b c : Formula (arithSignature ℤ) 3,
      a.cost ArithOp.mulCost + b.cost ArithOp.mulCost + c.cost ArithOp.mulCost + 1 =
        F.cost ArithOp.mulCost ∧
      (∀ {R : Type} [Ring R] (x : Fin 3 → R),
        evalZ x F = evalZ x a + evalZ x b * evalZ x c) := by
  intro F
  obtain ⟨a, b, c, hc, hev, _⟩ := Formula.exists_eval_eq_add_mul.{0} F
    (by simp [F, Fin.sum_univ_two, ArithOp.mulCost])
  exact ⟨a, b, c, hc, hev⟩

/-- Boundary witness at `r = 0, s = 0, M = 0` confirming no `1 ≤ s` side condition is needed. -/
theorem test_higman_empty_matrix :
    let Φ : Matrix (Fin 0) (Fin 2) (Formula (arithSignature ℤ) 3) := Matrix.of fun i => i.elim0
    ∃ (A₀ : Matrix (Fin (0 + mulCount Φ)) (Fin (2 + mulCount Φ)) ℤ)
      (A : Fin 3 → Matrix (Fin (0 + mulCount Φ)) (Fin (2 + mulCount Φ)) ℤ),
      (∀ e f, |A₀ e f| ≤ ((0 * max 0 1 : ℕ) : ℤ)) ∧
      (∀ i e f, |A i e f| ≤ ((0 * max 0 1 : ℕ) : ℤ)) := by
  intro Φ
  obtain ⟨A₀, A, hA₀, hA, _⟩ :=
    exists_higman_linearization.{0} Φ (s := 0) (M := 0) (fun i => i.elim0) (fun i => i.elim0)
  exact ⟨A₀, A, hA₀, hA⟩

end CslibFrontierTests.HigmanTrick

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.Noncommutative.CirclePricing

open Cslib.Circuits.Arithmetic Cslib.PartyTensor

/-! ### Concrete `d = 4` circle placement and balanced-interval `[1, 3)` checks -/

/-- The four `d = 4` circle sites are `(1, 0), (0, 1), (-1, 0), (0, -1)`. -/
example :
    circleSite 4 0 0 = 1 ∧ circleSite 4 0 1 = 0 ∧
    circleSite 4 1 0 = 0 ∧ circleSite 4 1 1 = 1 ∧
    circleSite 4 2 0 = -1 ∧ circleSite 4 2 1 = 0 ∧
    circleSite 4 3 0 = 0 ∧ circleSite 4 3 1 = -1 := by
  have h0 : 2 * Real.pi * ((0 : Fin 4).val : ℝ) / (4 : ℕ) = 0 := by norm_num
  have h1 : 2 * Real.pi * ((1 : Fin 4).val : ℝ) / (4 : ℕ) = Real.pi / 2 := by
    change 2 * Real.pi * (1 : ℕ) / (4 : ℕ) = Real.pi / 2; push_cast; ring
  have h2 : 2 * Real.pi * ((2 : Fin 4).val : ℝ) / (4 : ℕ) = Real.pi := by
    change 2 * Real.pi * (2 : ℕ) / (4 : ℕ) = Real.pi; push_cast; ring
  have h3 : 2 * Real.pi * ((3 : Fin 4).val : ℝ) / (4 : ℕ) = Real.pi / 2 + Real.pi := by
    change 2 * Real.pi * (3 : ℕ) / (4 : ℕ) = Real.pi / 2 + Real.pi; push_cast; ring
  simp only [circleSite_apply_zero, circleSite_apply_one, h0, h1, h2, h3,
    Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.cos_pi, Real.sin_pi, Real.cos_add_pi, Real.sin_add_pi]
  norm_num

private def interval4 : BalancedInterval 4 :=
  ⟨1, 3, by decide, by decide, by decide⟩

/-- Numerical `√2` evaluations for `d = 4`: consecutive chord distance and `[1, 3)` centroid norm.
-/
example :
    dist (circleSite 4 0) (circleSite 4 1) = √2 ∧
    ‖intervalCentroidSum interval4‖ = √2 := by
  refine ⟨?_, ?_⟩
  · rw [dist_circleSite_step (d := 4) 0 1 rfl]
    have hden : Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 4 := by norm_num
    rw [hden, Real.sin_pi_div_four]
    ring
  · rw [norm_intervalCentroidSum interval4]
    have hnum : Real.pi * ((interval4.stop - interval4.start : ℕ) : ℝ) / (4 : ℕ) = Real.pi / 2 := by
      change Real.pi * ((3 - 1 : ℕ) : ℝ) / (4 : ℕ) = Real.pi / 2
      norm_num
      ring
    have hden : Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 4 := by norm_num
    rw [hnum, hden, Real.sin_pi_div_two, Real.sin_pi_div_four]
    have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : √2 ≠ 0 := by positivity
    field_simp [hne]
    linarith

private def interval2 : BalancedInterval 2 :=
  ⟨0, 1, by decide, by decide, by decide⟩

/-- `d = 2` boundary and `module`-client checks exercising `intervalCentroidSum_eq`,
`auxSiteLeft_eq`, `auxSiteRight_eq`, and `norm_intervalCentroidSum` at `d = 2`. -/
example :
    intervalCentroidSum interval2 = circleSite 2 0 ∧
    ‖intervalCentroidSum interval2‖ = 1 ∧
    auxSiteLeft interval2 = (1 / 3 : ℝ) • circleSite 2 0 ∧
    auxSiteRight interval2 = -((1 / 3 : ℝ) • circleSite 2 0) := by
  have hsum : intervalCentroidSum interval2 = circleSite 2 0 := by
    rw [intervalCentroidSum_eq]
    have hfilt : (Finset.univ.filter fun j : Fin 2 => interval2.mem j) = {0} := by decide
    rw [hfilt, Finset.sum_singleton]
  have hnorm : ‖intervalCentroidSum interval2‖ = 1 := by
    rw [hsum, norm_circleSite]
  have hleft : auxSiteLeft interval2 = (1 / 3 : ℝ) • circleSite 2 0 := by
    rw [auxSiteLeft_eq, hnorm, hsum]
    norm_num
  exact ⟨hsum, hnorm, hleft, by rw [auxSiteRight_eq, hleft]⟩

/-- Client check: `FlatCase K` supplies a `SpectralSpace K (EuclideanSpace ℝ (Fin 2))` via
`SpectralSpace.nonempty_iff_isPrice`, giving exact price `4 · log₂ 3` for `doubled K (Fin 3) 2`
and universal circle rate `≤ 2π`. -/
example {K : Type} [Field K]
    (hK : Cslib.Circuits.Arithmetic.Separation.TwoCases.FlatCase K) :
    ∃ S : SpectralSpace K (EuclideanSpace ℝ (Fin 2)),
      S.delta (Finset.univ.image (circleSite 4)) ≤ 2 * Real.pi ∧
      S.toPricedSpace.priceBits (circleSite 4)
        (noncommWordTensor K (doubled K (Fin 3) 2) 4) = ↑((4 : ℝ) * Real.logb 2 3) := by
  have hisPrice : IsPrice K (dist : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) :=
    isPrice_of_finset fun A => hK 2 A Subtype.val
  obtain ⟨S⟩ := (SpectralSpace.nonempty_iff_isPrice (K := K)
    (X := EuclideanSpace ℝ (Fin 2))).mpr hisPrice
  refine ⟨S, delta_circleSite_le_two_pi S 4, ?_⟩
  have h := priceBits_noncommWordTensor_doubled S 2 (n := 3) (by decide)
  norm_num at h ⊢
  exact h

end CslibFrontierTests.Computability.Circuit.Arithmetic.Noncommutative.CirclePricing
