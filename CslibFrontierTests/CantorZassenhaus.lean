/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Init
import CslibFrontier.Algorithms.Algebra.CantorZassenhaus
import CslibFrontier.Languages.Probabilistic.Sampling.F4
import Mathlib.Algebra.Field.ZMod

/-!
# Cantor–Zassenhaus finite-field root-finding tests

Ordinary-module client checks for `Cslib.Algorithms.Algebra.CantorZassenhaus`, covering:

- Odd-characteristic splitting (`ZMod 5`, `q = 5`): distinguishes a sample (`a = 0`) that splits
  `(X - 1)(X - 2)` into two linear factors and recovers both roots from a sample (`a = 4`) that
  retains the quadratic factor unsplit and yields `[]` from `extractLinearRoots`. Also verifies
  that `linearPartCL` strips the irreducible quadratic factor `X^2 + 2`, and checks both splitting
  and retention outcomes in the support of 1-round `findRootsCZ`.
- Characteristic-two splitting (`QuadraticAlgebra (ZMod 2) 1 1`, `q = 4`): distinguishes a sample
  (`a = 1`) whose Frobenius trace polynomial splits `(X - 1)(X - θ)` into two linear factors and
  recovers both roots from a nonzero sample (`a = θ`) that retains the quadratic factor unsplit and
  yields `[]`, both deterministically via `czRefineList` and in the support of 1-round
  `findRootsCZ`.
- Boundary cases: zero-round schedule, already-linear input, irreducible quadratic input, and
  nonzero constant input, together with concrete instantiations of `ofCoeffList_powModCL`,
  `isQueryBounded_findRootsCZ`, `findRootsCZ_sound`, and `findRootsCZ_complete`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.CantorZassenhaus

open Polynomial Polynomial.CoeffList Cslib Cslib.Algorithms.Algebra.CantorZassenhaus
open scoped ENNReal

private theorem mem_support_findRootsCZ_one {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {p : List F} (a : F)
    (hlen : ¬ (linearPartCL (Fintype.card F) p).length ≤ 1) :
    extractLinearRoots (czRefineList (Fintype.card F) a [linearPartCL (Fintype.card F) p]) ∈
      (ProbComp.eval (findRootsCZ (F := F) 1 p)).support := by
  rw [findRootsCZ]
  simp only [hlen, ↓reduceIte, ProbComp.eval_bind, PMF.mem_support_bind_iff]
  refine ⟨czRefineList (Fintype.card F) a [linearPartCL (Fintype.card F) p], ?_, by simp⟩
  rw [czLoopFacs, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.mem_support_bind_iff]
  exact ⟨a, by simp, by simp [czLoopFacs]⟩

/-! ### Odd-characteristic case: `F = ZMod 5` -/

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- `(X - 1)(X - 2) = X^2 + 2X + 2` over `ZMod 5`. -/
private def gOdd : List (ZMod 5) := [2, 2, 1]

/-- Irreducible quadratic `X^2 + 2` over `ZMod 5`. -/
private def irredOdd : List (ZMod 5) := [2, 0, 1]

/-- `(X - 1)(X - 2)(X^2 + 2)` over `ZMod 5`: two linear roots plus an irreducible quadratic. -/
private def pOdd : List (ZMod 5) := CoeffList.mul gOdd irredOdd

-- `linearPartCL` isolates the quadratic linear part and drops the irreducible quadratic `X^2 + 2`.
example : (linearPartCL 5 pOdd).length = 3 := by decide +kernel
example : (linearPartCL 5 irredOdd).length = 1 := by decide +kernel
example : (linearPartCL 5 gOdd).length = 3 := by decide +kernel

-- Sample `a = 0` splits `gOdd` into two linear factors and extracts both roots `1` and `2`.
example : (czRefineList 5 (0 : ZMod 5) [gOdd]).length = 2 := by decide +kernel
example : ∀ f ∈ czRefineList 5 (0 : ZMod 5) [gOdd], f.length = 2 := by decide +kernel
example : 1 ∈ extractLinearRoots (czRefineList 5 (0 : ZMod 5) [gOdd]) ∧
    2 ∈ extractLinearRoots (czRefineList 5 (0 : ZMod 5) [gOdd]) := by decide +kernel
example : (extractLinearRoots (czRefineList 5 (0 : ZMod 5) [gOdd])).length = 2 := by decide +kernel

-- Sample `a = 4` fails to split `gOdd`, retaining the quadratic factor unsplit and yielding `[]`.
example : czRefineList 5 (4 : ZMod 5) [gOdd] = [gOdd] := by decide +kernel
example : extractLinearRoots (czRefineList 5 (4 : ZMod 5) [gOdd]) = [] := by decide +kernel

-- One-round `findRootsCZ` on `gOdd` has BOTH the split root list and `[]` (retained quadratic)
-- in its support.
private theorem odd_split_mem_support :
    extractLinearRoots (czRefineList 5 (0 : ZMod 5) [linearPartCL 5 gOdd]) ∈
      (ProbComp.eval (findRootsCZ (F := ZMod 5) 1 gOdd)).support := by
  have h := mem_support_findRootsCZ_one (p := gOdd) (0 : ZMod 5) (by rw [ZMod.card]; decide +kernel)
  simpa only [ZMod.card] using h

private theorem odd_split_has_both_roots :
    1 ∈ extractLinearRoots (czRefineList 5 (0 : ZMod 5) [linearPartCL 5 gOdd]) ∧
    2 ∈ extractLinearRoots (czRefineList 5 (0 : ZMod 5) [linearPartCL 5 gOdd]) := by
  decide +kernel

private theorem odd_retain_mem_support :
    ([] : List (ZMod 5)) ∈ (ProbComp.eval (findRootsCZ (F := ZMod 5) 1 gOdd)).support := by
  have h := mem_support_findRootsCZ_one (p := gOdd) (4 : ZMod 5) (by rw [ZMod.card]; decide +kernel)
  have hret : extractLinearRoots (czRefineList 5 (4 : ZMod 5) [linearPartCL 5 gOdd]) = [] := by
    decide +kernel
  simpa only [ZMod.card, hret] using h

-- Purely irreducible input `X^2 + 2` has trivial linear part, so `findRootsCZ` returns `[]`
-- immediately without drawing any samples.
example : ProbComp.eval (findRootsCZ (F := ZMod 5) 3 irredOdd) = PMF.pure [] := by
  have hlen : (linearPartCL 5 irredOdd).length ≤ 1 := by decide +kernel
  simp [findRootsCZ, hlen]

-- Fixed-round schedule boundary cases: 0 rounds retains the quadratic (`[]`), while an already
-- linear polynomial `[4, 1] = X - 1` succeeds with 0 rounds.
example : ProbComp.eval (findRootsCZ (F := ZMod 5) 0 gOdd) = PMF.pure [] := by
  have hlen : ¬ (linearPartCL 5 gOdd).length ≤ 1 := by decide +kernel
  have hex : extractLinearRoots [linearPartCL 5 gOdd] = [] := by decide +kernel
  simp [findRootsCZ, hlen, czLoopFacs, hex]

example : ProbComp.eval (findRootsCZ (F := ZMod 5) 0 ([4, 1] : List (ZMod 5))) = PMF.pure [1] := by
  have hlen : ¬ (linearPartCL 5 ([4, 1] : List (ZMod 5))).length ≤ 1 := by decide +kernel
  have hex : extractLinearRoots [linearPartCL 5 ([4, 1] : List (ZMod 5))] = [1] := by
    decide +kernel
  simp [findRootsCZ, hlen, czLoopFacs, hex]

-- Concrete instantiations of public headline theorems on `pOdd` and `gOdd`.
example : ofCoeffList (powModCL ([0, 1] : List (ZMod 5)) 5 gOdd) =
    (ofCoeffList ([0, 1] : List (ZMod 5))) ^ 5 % ofCoeffList gOdd :=
  ofCoeffList_powModCL [0, 1] 5 gOdd

example : (findRootsCZ (F := ZMod 5) 5 pOdd).IsQueryBounded 5 :=
  isQueryBounded_findRootsCZ 5 pOdd

example {roots : List (ZMod 5)}
    (hmem : roots ∈ (ProbComp.eval (findRootsCZ (F := ZMod 5) 5 pOdd)).support) :
    ∀ r ∈ roots, (ofCoeffList pOdd).eval r = 0 :=
  findRootsCZ_sound 5 pOdd hmem

example : (ProbComp.eval (findRootsCZ (F := ZMod 5) 5 gOdd)).toOuterMeasure
    {roots | ∃ r : ZMod 5, (ofCoeffList gOdd).eval r = 0 ∧ r ∉ roots} ≤
    (2 ^ 2 : ℝ≥0∞) * ((2 : ℝ≥0∞) / 3) ^ 5 := by
  have hne : ofCoeffList gOdd ≠ 0 := by
    intro h0
    have hc := congr_arg (fun P : Polynomial (ZMod 5) => P.coeff 0) h0
    simp only [gOdd, ofCoeffList_cons, Polynomial.coeff_add, Polynomial.coeff_C_zero,
      Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul, add_zero,
      Polynomial.coeff_zero] at hc
    exact (by decide : (2 : ZMod 5) ≠ 0) hc
  have hdeg : (ofCoeffList gOdd).natDegree ≤ 2 := by
    have h := natDegree_ofCoeffList_le gOdd
    have hlen : gOdd.length = 3 := rfl
    omega
  exact findRootsCZ_complete 5 gOdd hne hdeg

-- Nonzero constant boundary case: `d = 0` gives zero missing-root probability.
example : (ProbComp.eval (findRootsCZ (F := ZMod 5) 2 ([3] : List (ZMod 5)))).toOuterMeasure
    {roots | ∃ r : ZMod 5, (ofCoeffList ([3] : List (ZMod 5))).eval r = 0 ∧ r ∉ roots} ≤ 0 := by
  have hne : ofCoeffList ([3] : List (ZMod 5)) ≠ 0 := by
    intro h0
    have hc := congr_arg (fun P : Polynomial (ZMod 5) => P.coeff 0) h0
    simp only [ofCoeffList_cons, Polynomial.coeff_add, Polynomial.coeff_C_zero,
      Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul, add_zero,
      Polynomial.coeff_zero] at hc
    exact (by decide : (3 : ZMod 5) ≠ 0) hc
  have hdeg : (ofCoeffList ([3] : List (ZMod 5))).natDegree ≤ 0 := by
    have := natDegree_ofCoeffList_le ([3] : List (ZMod 5))
    simp at this
    omega
  simpa using findRootsCZ_complete (d := 0) 2 ([3] : List (ZMod 5)) hne hdeg

/-! ### Characteristic-two case: `F = GF(4) = QuadraticAlgebra (ZMod 2) 1 1` -/

private abbrev F4 := QuadraticAlgebra (ZMod 2) 1 1
private def theta : F4 := ⟨0, 1⟩

/-- `(X - 1)(X - θ) = X^2 + (θ + 1)X + θ` over `GF(4)`. -/
private def gEven : List F4 := [theta, theta + 1, 1]

/-- `(X - 1)^2 (X - θ)` over `GF(4)`: multiplicity-2 root at `1` and simple root at `θ`. -/
private def pEven : List F4 := CoeffList.mul [1, 1] gEven

-- `linearPartCL` extracts the squarefree quadratic linear part (removing the multiplicity of `1`).
example : (linearPartCL 4 pEven).length = 3 := by decide +kernel
example : (linearPartCL 4 gEven).length = 3 := by decide +kernel

-- Sample `a = 1` produces a Frobenius trace polynomial that splits `gEven` into two linear
-- factors and recovers both roots `1` and `θ`.
example : (czRefineList 4 (1 : F4) [gEven]).length = 2 := by decide +kernel
example : ∀ f ∈ czRefineList 4 (1 : F4) [gEven], f.length = 2 := by decide +kernel
example : (1 : F4) ∈ extractLinearRoots (czRefineList 4 (1 : F4) [gEven]) ∧
    theta ∈ extractLinearRoots (czRefineList 4 (1 : F4) [gEven]) := by decide +kernel
example : (extractLinearRoots (czRefineList 4 (1 : F4) [gEven])).length = 2 := by decide +kernel

-- Nonzero sample `a = θ` has `Tr(θ * 1) = Tr(θ) = 1` and `Tr(θ * θ) = Tr(θ + 1) = 1`, so it fails
-- to split `gEven`, retains the quadratic factor unsplit, and yields `[]`.
example : czRefineList 4 theta [gEven] = [gEven] := by decide +kernel
example : extractLinearRoots (czRefineList 4 theta [gEven]) = [] := by decide +kernel

-- One-round `findRootsCZ` on `gEven` over `GF(4)` has BOTH the split root list and `[]` (retained
-- quadratic) in its support.
private theorem even_split_mem_support :
    extractLinearRoots (czRefineList 4 (1 : F4) [linearPartCL 4 gEven]) ∈
      (ProbComp.eval (findRootsCZ (F := F4) 1 gEven)).support := by
  have h := mem_support_findRootsCZ_one (p := gEven) (1 : F4)
    (by rw [Cslib.F4.card]; decide +kernel)
  simpa only [Cslib.F4.card] using h

private theorem even_split_has_both_roots :
    (1 : F4) ∈ extractLinearRoots (czRefineList 4 (1 : F4) [linearPartCL 4 gEven]) ∧
    theta ∈ extractLinearRoots (czRefineList 4 (1 : F4) [linearPartCL 4 gEven]) := by
  decide +kernel

private theorem even_retain_mem_support :
    ([] : List F4) ∈ (ProbComp.eval (findRootsCZ (F := F4) 1 gEven)).support := by
  have h := mem_support_findRootsCZ_one (p := gEven) theta (by rw [Cslib.F4.card]; decide +kernel)
  have hret : extractLinearRoots (czRefineList 4 theta [linearPartCL 4 gEven]) = [] := by
    decide +kernel
  simpa only [Cslib.F4.card, hret] using h

-- Concrete instantiations of public headline theorems on `gEven` over `GF(4)`.
example : (findRootsCZ (F := F4) 5 gEven).IsQueryBounded 5 :=
  isQueryBounded_findRootsCZ 5 gEven

example {roots : List F4}
    (hmem : roots ∈ (ProbComp.eval (findRootsCZ (F := F4) 5 gEven)).support) :
    ∀ r ∈ roots, (ofCoeffList gEven).eval r = 0 :=
  findRootsCZ_sound 5 gEven hmem

example : (ProbComp.eval (findRootsCZ (F := F4) 5 gEven)).toOuterMeasure
    {roots | ∃ r : F4, (ofCoeffList gEven).eval r = 0 ∧ r ∉ roots} ≤
    (2 ^ 2 : ℝ≥0∞) * ((2 : ℝ≥0∞) / 3) ^ 5 := by
  have hne : ofCoeffList gEven ≠ 0 := by
    intro h0
    have hc := congr_arg (fun P : Polynomial F4 => P.coeff 0) h0
    simp only [gEven, ofCoeffList_cons, Polynomial.coeff_add, Polynomial.coeff_C_zero,
      Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul, add_zero,
      Polynomial.coeff_zero] at hc
    exact (by decide : theta ≠ 0) hc
  have hdeg : (ofCoeffList gEven).natDegree ≤ 2 := by
    have h := natDegree_ofCoeffList_le gEven
    have hlen : gEven.length = 3 := rfl
    omega
  exact findRootsCZ_complete 5 gEven hne hdeg

end CslibFrontierTests.CantorZassenhaus
