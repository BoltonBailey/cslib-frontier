/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.Lean.LCP.MurtyLemkeTrap
import Mathlib.Algebra.Field.ZMod
meta import CslibFrontier.Algorithms.Lean.LCP.MurtyLemkeTrap

/-!
# Concrete tests for `CslibFrontier.Algorithms.Lean.LCP.MurtyLemkeTrap`

Exercises:
1. Kernel evaluation (`decide +kernel`) of principal and block pivoting on `murtyLCP` over `ℚ`:
   Murty's smallest-index rule (`bardRule`) on `murtyLCP (2 : ℚ) n` for `n = 0, 1, 2, 3`
   (`0, 1, 3, 7` pivots), the most-negative rule (`mostNegativeRule`) on `murtyLCP (2 : ℚ) 3`
   and the unscaled `murtyLCP (1 : ℚ) 3` (`7` pivots), Kostreva's all-switches block rule
   (`upperKostrevaBlockRun`) on `murtyLCP (2 : ℚ) 4` (`4` steps), and `.stuck` reporting when
   an abstaining rule returns `none` at an infeasible basis on `murtyLCP (2 : ℚ) 2`.
2. Kernel evaluation (`decide +kernel`) of Lemke's complementary pivot algorithm (`lemkeRun`,
   directly invoking `Dictionary.pivot` and `Dictionary.blandLeaving`) on `(murtyLCP 2 n, 1)` over
   `ℚ` for `n = 3, 4`, confirming exact pivot counts `8, 16`, exact intermediate
   covering variable values `z₀ = 4 / k` for `k = 1, …, 7` at `n = 3` and `z₀ = 8 / 15`
   at `f = 15` for `n = 4`, and recovery of the full solution vectors `z = (0, 0, 1)`,
   `w = (4, 2, 0)` at `n = 3` and `z = (0, 0, 0, 1)`, `w = (8, 4, 2, 0)` (with auxiliary
   covering variable `z₀ = 0`) at `n = 4`.
3. External-module unfolding check for `@[expose] def lemkeBasis`.
4. Fidelity checks for weakened hypotheses, characteristic-`2` `lemkeConeVal_eq`, and guarded
   `lemkeRun` / `lemkeRun_sound`.
5. Degenerate `z₀` minimum-ratio tie-break and genuine ray termination witnesses.
6. Non-vacuous runtime regression checks (`#guard`) exercising materialized `upperBasicVal`,
   `upperBasicValOfVec`, `upperKostrevaBlockRun`, and `upperPrincipalRun` at dimensions
   (`n = 26, 50` for back-substitution, `n = 10, 20` for block pivoting, and `127` sequential
   pivots for single-coordinate principal pivoting) where unmaterialized closures blow up.
-/

-- The `#guard` checks in section 6 evaluate compiled materialized definitions at dimensions
-- (`n = 10, 20, 26, 50`) beyond kernel unrolling; this test module has no public exports.
set_option linter.hashCommand false
set_option linter.privateModule false

namespace CslibFrontierTests.Algorithms.Lean.LCP.MurtyLemkeTrap

open Cslib.Algorithms.Lean.LCP Cslib.Algorithms.Lean.Simplex

/-! ### 1. Kernel execution of principal pivoting and Kostreva block pivoting -/

-- Kernel check: `bardRule` takes exact `2 ^ n - 1` pivots (`0, 1, 3, 7`) on `murtyLCP (2 : ℚ) n`
-- for `n = 0, 1, 2, 3`; `mostNegativeRule` takes `7` pivots on `murtyLCP (2 : ℚ) 3` and
-- `murtyLCP (1 : ℚ) 3`; `upperKostrevaBlockRun` takes `4` steps on `murtyLCP (2 : ℚ) 4`; and an
-- abstaining rule returns `.stuck` at an infeasible basis on `murtyLCP (2 : ℚ) 2`.
example :
    let isSolved {n : ℕ} : PrincipalOutcome n → Bool
      | .solved _ => true
      | .stuck _ => false
      | .outOfFuel _ => false
    let isStuck {n : ℕ} : PrincipalOutcome n → Bool
      | .stuck _ => true
      | _ => false
    isSolved (upperPrincipalRun bardRule (murtyUpperMatrix (2 : ℚ) 0)
        (murtyScaledRhs (2 : ℚ) 0) (fun _ => false) 0) = true ∧
    isSolved (upperPrincipalRun bardRule (murtyUpperMatrix (2 : ℚ) 1)
        (murtyScaledRhs (2 : ℚ) 1) (fun _ => false) 0) = false ∧
    isSolved (upperPrincipalRun bardRule (murtyUpperMatrix (2 : ℚ) 1)
        (murtyScaledRhs (2 : ℚ) 1) (fun _ => false) 1) = true ∧
    isSolved (upperPrincipalRun bardRule (murtyUpperMatrix (2 : ℚ) 2)
        (murtyScaledRhs (2 : ℚ) 2) (fun _ => false) 2) = false ∧
    isSolved (upperPrincipalRun bardRule (murtyUpperMatrix (2 : ℚ) 2)
        (murtyScaledRhs (2 : ℚ) 2) (fun _ => false) 3) = true ∧
    isSolved (upperPrincipalRun bardRule (murtyUpperMatrix (2 : ℚ) 3)
        (murtyScaledRhs (2 : ℚ) 3) (fun _ => false) 6) = false ∧
    isSolved (upperPrincipalRun bardRule (murtyUpperMatrix (2 : ℚ) 3)
        (murtyScaledRhs (2 : ℚ) 3) (fun _ => false) 7) = true ∧
    isSolved (upperPrincipalRun mostNegativeRule (murtyUpperMatrix (2 : ℚ) 3)
        (murtyScaledRhs (2 : ℚ) 3) (fun _ => false) 6) = false ∧
    isSolved (upperPrincipalRun mostNegativeRule (murtyUpperMatrix (2 : ℚ) 3)
        (murtyScaledRhs (2 : ℚ) 3) (fun _ => false) 7) = true ∧
    isSolved (upperPrincipalRun mostNegativeRule (murtyUpperMatrix (1 : ℚ) 3)
        (murtyScaledRhs (1 : ℚ) 3) (fun _ => false) 6) = false ∧
    isSolved (upperPrincipalRun mostNegativeRule (murtyUpperMatrix (1 : ℚ) 3)
        (murtyScaledRhs (1 : ℚ) 3) (fun _ => false) 7) = true ∧
    isSolved (upperKostrevaBlockRun (murtyUpperMatrix (2 : ℚ) 4)
        (murtyScaledRhs (2 : ℚ) 4) (fun _ => false) 3) = false ∧
    isSolved (upperKostrevaBlockRun (murtyUpperMatrix (2 : ℚ) 4)
        (murtyScaledRhs (2 : ℚ) 4) (fun _ => false) 4) = true ∧
    isStuck (upperPrincipalRun (fun _ => none) (murtyUpperMatrix (2 : ℚ) 2)
        (murtyScaledRhs (2 : ℚ) 2) (fun _ => false) 1) = true := by
  decide +kernel

/-! ### 2. Kernel execution of Lemke's algorithm via `Dictionary.pivot` -/

-- Kernel check: Lemke's algorithm on `(murtyLCP (2 : ℚ) 3, 1)` executes exact `8 = 2 ^ 3`
-- pivots with intermediate values `z₀ = 4 / k` for `k = 1, …, 7` and solves at `f = 8` with
-- `z = (0, 0, 1)`, `w = (4, 2, 0)`.
example :
    let tag (o : LemkeOutcome 3 ℚ) : Bool × ℚ :=
      match o with
      | .solved D => (true, D.basicSolution (lemkeZ0Var 3))
      | .outOfFuel D _ => (false, D.rhs (lemkeZ0Var 3))
      | .rayTermination _ _ => (false, -1)
    let L := murtyLCP (2 : ℚ) 3
    let d : Fin 3 → ℚ := fun _ => 1
    let getZW (o : LemkeOutcome 3 ℚ) : Option (ℚ × ℚ × ℚ × ℚ × ℚ × ℚ) :=
      match o with
      | .solved D => some
          (D.basicSolution (lemkeZVar ⟨0, by decide⟩),
           D.basicSolution (lemkeZVar ⟨1, by decide⟩),
           D.basicSolution (lemkeZVar ⟨2, by decide⟩),
           D.basicSolution (lemkeWVar ⟨0, by decide⟩),
           D.basicSolution (lemkeWVar ⟨1, by decide⟩),
           D.basicSolution (lemkeWVar ⟨2, by decide⟩))
      | _ => none
    (List.range 9).map (fun f => tag (lemkeRun L d f)) =
      [(false, 0), (false, 4), (false, 2), (false, 4 / 3), (false, 1),
        (false, 4 / 5), (false, 2 / 3), (false, 4 / 7), (true, 0)] ∧
    getZW (lemkeRun L d 8) = some (0, 0, 1, 4, 2, 0) := by
  decide +kernel

-- Kernel check: Lemke's algorithm on `(murtyLCP (2 : ℚ) 4, 1)` exhausts fuel at `f = 15` with
-- intermediate covering variable `z₀ = 8 / 15` (`lemkeZ0Var 4`) and solves at `f = 16` with
-- auxiliary covering variable `z₀ = 0` and solution vectors `z = (0, 0, 0, 1)`, `w = (8, 4, 2, 0)`.
example :
    let L := murtyLCP (2 : ℚ) 4
    let d : Fin 4 → ℚ := fun _ => 1
    let z0At (o : LemkeOutcome 4 ℚ) : Bool × ℚ :=
      match o with
      | .solved D => (true, D.basicSolution (lemkeZ0Var 4))
      | .outOfFuel D _ => (false, D.rhs (lemkeZ0Var 4))
      | .rayTermination _ _ => (false, -1)
    let getZW (o : LemkeOutcome 4 ℚ) : Option ((ℚ × ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ × ℚ)) :=
      match o with
      | .solved D => some
          ((D.basicSolution (lemkeZVar ⟨0, by decide⟩),
            D.basicSolution (lemkeZVar ⟨1, by decide⟩),
            D.basicSolution (lemkeZVar ⟨2, by decide⟩),
            D.basicSolution (lemkeZVar ⟨3, by decide⟩)),
           (D.basicSolution (lemkeWVar ⟨0, by decide⟩),
            D.basicSolution (lemkeWVar ⟨1, by decide⟩),
            D.basicSolution (lemkeWVar ⟨2, by decide⟩),
            D.basicSolution (lemkeWVar ⟨3, by decide⟩)))
      | _ => none
    let o15 := lemkeRun L d 15
    let o16 := lemkeRun L d 16
    z0At o15 = (false, 8 / 15) ∧
    z0At o16 = (true, 0) ∧
    getZW o16 = some ((0, 0, 0, 1), (8, 4, 2, 0)) := by
  decide +kernel

/-! ### 3. External-module unfolding check -/

-- Concrete external-module unfolding check for `@[expose] def lemkeBasis` at `n = 2`.
example :
    lemkeBasis 2 1 = {lemkeZ0Var 2, lemkeWVar 1} ∧
      lemkeBasis 2 2 = {lemkeZ0Var 2, lemkeZVar 0} := by
  decide

/-! ### 4. Fidelity checks for weakened hypotheses and guarded `lemkeRun` -/

-- `compW_compZ_murty_top` holds at `α = 0`, `lemkeConeVal_eq` holds in characteristic `2`
-- (`ZMod 2`), `lemkeRun` rejects uncovered negative rows instead of returning `.solved`, and
-- `lemkeRun_sound` certifies solved outputs.
example :
    compW (grayBasis 3 (2 ^ 3 - 1))
        (upperBasicVal (murtyUpperMatrix (0 : ℚ) 3) (murtyScaledRhs (0 : ℚ) 3)
          (grayBasis 3 (2 ^ 3 - 1))) =
      (murtyUniqueSolution (K := ℚ) le_rfl 3).w ∧
    (have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    upperBasicVal (murtyUpperMatrix (2 : ZMod 2) 2)
        (fun j => murtyScaledRhs (2 : ZMod 2) 2 j + 1) (grayBasis 2 1) 0 =
      (-KleeMinty.bitSign (K := ZMod 2) 1 0) *
        ((2 : ZMod 2) ^ (2 - 1 - 0) - ((2 * (1 / 2 ^ (0 + 1)) + 1 : ℕ) : ZMod 2) * 1)) ∧
    (∃ D e, lemkeRun ⟨(1 : Matrix (Fin 2) (Fin 2) ℚ), ![-1, -2]⟩ ![1, 0] 2 =
        .rayTermination D e) ∧
    (∃ D, lemkeRun (murtyLCP (2 : ℚ) 2) (fun _ => 1) 4 = .solved D ∧
      ∃ s : LCPSolution (murtyLCP (2 : ℚ) 2),
        ∀ i : Fin 2,
          s.w i = D.basicSolution (lemkeWVar i) ∧
          s.z i = D.basicSolution (lemkeZVar i) ∧
          s.z i = ((murtyUniqueSolution (K := ℚ) (α := 2) (by norm_num) 2).z i)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨(compW_compZ_murty_top (K := ℚ) le_rfl 3).1,
    lemkeConeVal_eq (K := ZMod 2) (by decide : 1 < 2 ^ 2) 1 0,
    ⟨lemkeInitDict ⟨(1 : Matrix (Fin 2) (Fin 2) ℚ), ![-1, -2]⟩ ![1, 0], lemkeZ0Var 2, ?_⟩, ?_⟩
  · have hneg : ¬ ∀ i : Fin 2, (0 : ℚ) ≤ ![-1, -2] i := by decide
    have hbad :
        ¬ ∀ i : Fin 2, (0 : ℚ) ≤ ![1, 0] i ∧ (![-1, -2] i < 0 → (0 : ℚ) < ![1, 0] i) := by
      decide
    simp only [lemkeRun, hneg, ↓reduceIte]
    split_ifs <;> first | rfl | contradiction
  · obtain ⟨D, hsol, _, _, _, hz⟩ :=
      (lemkeRun_murty_exact (K := ℚ) (n := 2) (by omega) 4).2 (by omega)
    obtain ⟨s, hsw, hsz⟩ := lemkeRun_sound hsol
    exact ⟨D, hsol, s, fun i => ⟨hsw i, hsz i, (hsz i).trans (hz i).2⟩⟩

/-! ### 5. Degenerate `z₀` minimum-ratio tie-break and genuine ray termination -/

-- Positive witness: on the solvable degenerate symmetric PSD LCP `M = !![1, 0; 0, 0]`,
-- `q = ![-1, 0]`, `d = ![1, 1]`, `z₀` ties with `w₁` at minimum ratio `1`; `lemkeLeaving`
-- breaks the tie in favor of `z₀`, so `lemkeRun` returns `.solved` in exact `2` pivots (and
-- stays `.solved` for larger fuel `f ≥ 3` instead of hitting spurious `.rayTermination`) with
-- `z = (1, 0)`, `w = (0, 0)`, and `z₀ = 0`.
example :
    let L : LCPInstance 2 ℚ := ⟨!![1, 0; 0, 0], ![-1, 0]⟩
    let d : Fin 2 → ℚ := ![1, 1]
    let check : LemkeOutcome 2 ℚ → Bool
      | .solved D =>
        decide (D.basicSolution (lemkeZVar ⟨0, by decide⟩) = 1 ∧
          D.basicSolution (lemkeZVar ⟨1, by decide⟩) = 0 ∧
          D.basicSolution (lemkeWVar ⟨0, by decide⟩) = 0 ∧
          D.basicSolution (lemkeWVar ⟨1, by decide⟩) = 0 ∧
          D.basicSolution (lemkeZ0Var 2) = 0)
      | _ => false
    check (lemkeRun L d 1) = false ∧
      check (lemkeRun L d 2) = true ∧
      check (lemkeRun L d 3) = true := by
  decide +kernel

-- Negative witness: on the infeasible LCP `M = !![-1]`, `q = ![-1]`, `d = ![1]`, `lemkeRun`
-- terminates on a secondary ray (`.rayTermination`), matching infeasibility of the instance.
example :
    let L : LCPInstance 1 ℚ := ⟨!![-1], ![-1]⟩
    let d : Fin 1 → ℚ := ![1]
    let isRay : LemkeOutcome 1 ℚ → Bool
      | .rayTermination _ _ => true
      | _ => false
    isRay (lemkeRun L d 2) = true ∧ IsEmpty (LCPSolution L) := by
  refine ⟨by decide +kernel, ⟨fun s => ?_⟩⟩
  have heq := congrFun s.eq_rhs 0
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, neg_mul, one_mul, sub_neg_eq_add] at heq
  have hnonneg : (0 : ℚ) ≤ s.w 0 + s.z 0 := add_nonneg (s.nonneg_w 0) (s.nonneg_z 0)
  rw [heq] at hnonneg
  exact absurd hnonneg (by decide)

/-! ### 6. Materialized back-substitution and pivoting runtime regression checks -/

-- Non-vacuous runtime checks for materialized `upperBasicVal` / `upperBasicValOfVec` at `n = 0`,
-- `n = 1`, `n = 26`, and `n = 50`, including full-vector reflected-Gray closed-form verification
-- at `n = 26` and multi-output `List.ofFn`, `mostNegativeRule`, `decide (∀ i, ...)`, and `compZ`
-- evaluation directly on `upperBasicVal` at `n = 50`.
#guard (upperBasicValOfVec (murtyUpperMatrix (2 : ℚ) 0) (murtyScaledRhs (2 : ℚ) 0)
    (Vector.ofFn fun _ => true)).size = 0
#guard upperBasicVal (murtyUpperMatrix (2 : ℚ) 1) (murtyScaledRhs (2 : ℚ) 1)
    (fun _ => true) ⟨0, by decide⟩ = 1
#guard upperBasicVal (murtyUpperMatrix (2 : ℚ) 26) (murtyScaledRhs (2 : ℚ) 26)
    (fun _ => true) ⟨0, by decide⟩ = -(2 : ℚ) ^ 25
#guard upperBasicVal (murtyUpperMatrix (2 : ℚ) 50) (murtyScaledRhs (2 : ℚ) 50)
    (fun _ => true) ⟨0, by decide⟩ = -(2 : ℚ) ^ 49
#guard
  let M := murtyUpperMatrix (2 : ℚ) 26
  let q := murtyScaledRhs (2 : ℚ) 26
  let B := grayBasis 26 42000000
  let x := upperBasicValOfVec M q (Vector.ofFn B)
  (List.finRange 26).all fun i =>
    x[i] == (-KleeMinty.bitSign (K := ℚ) 42000000 i.val) * (2 : ℚ) ^ (25 - i.val)
#guard
  let M := murtyUpperMatrix (2 : ℚ) 50
  let q := murtyScaledRhs (2 : ℚ) 50
  let N := 2 ^ 19 - 1
  let B := grayBasis 50 N
  let Btop := grayBasis 50 (2 ^ 50 - 1)
  let xTop := upperBasicVal M q Btop
  List.ofFn (upperBasicVal M q B) ==
    List.ofFn (fun i : Fin 50 => (-KleeMinty.bitSign (K := ℚ) N i.val) * (2 : ℚ) ^ (49 - i.val)) &&
  mostNegativeRule (upperBasicVal M q B) == some ⟨19, by decide⟩ &&
  decide (∀ i : Fin 50, 0 ≤ xTop i) &&
  List.ofFn (compZ Btop xTop) == List.ofFn (fun i : Fin 50 => if i.val = 49 then (1 : ℚ) else 0)

-- Non-vacuous runtime checks for materialized `upperKostrevaBlockRun` at `n = 10` and `n = 20`:
-- exact `n`-step termination and full-basis recovery `grayBasis n (2 ^ n - 1)`.
#guard
  let M := murtyUpperMatrix (2 : ℚ) 10
  let q := murtyScaledRhs (2 : ℚ) 10
  let out9 := upperKostrevaBlockRun M q (fun _ => false) 9
  let out10 := upperKostrevaBlockRun M q (fun _ => false) 10
  (match out9 with | .outOfFuel _ => true | _ => false) &&
  (match out10 with
   | .solved B => List.ofFn B == List.ofFn (grayBasis 10 (2 ^ 10 - 1))
   | _ => false)
#guard
  let M := murtyUpperMatrix (2 : ℚ) 20
  let q := murtyScaledRhs (2 : ℚ) 20
  let out19 := upperKostrevaBlockRun M q (fun _ => false) 19
  let out20 := upperKostrevaBlockRun M q (fun _ => false) 20
  (match out19 with | .outOfFuel _ => true | _ => false) &&
  (match out20 with
   | .solved B => List.ofFn B == List.ofFn (grayBasis 20 (2 ^ 20 - 1))
   | _ => false)

-- Non-vacuous runtime checks for materialized `upperPrincipalRun`: `127` sequential Bard pivots
-- at `n = 7` and `63` sequential most-negative pivots at `n = 6` (`α = 1`).
#guard
  let M := murtyUpperMatrix (2 : ℚ) 7
  let q := murtyScaledRhs (2 : ℚ) 7
  let out126 := upperPrincipalRun bardRule M q (fun _ => false) 126
  let out127 := upperPrincipalRun bardRule M q (fun _ => false) 127
  (match out126 with
   | .outOfFuel B => List.ofFn B == List.ofFn (grayBasis 7 126)
   | _ => false) &&
  (match out127 with
   | .solved B => List.ofFn B == List.ofFn (grayBasis 7 127)
   | _ => false)
#guard
  let M := murtyUpperMatrix (1 : ℚ) 6
  let q := murtyScaledRhs (1 : ℚ) 6
  let out62 := upperPrincipalRun mostNegativeRule M q (fun _ => false) 62
  let out63 := upperPrincipalRun mostNegativeRule M q (fun _ => false) 63
  (match out62 with | .outOfFuel _ => true | _ => false) &&
  (match out63 with
   | .solved B => List.ofFn B == List.ofFn (grayBasis 6 63)
   | _ => false)

end CslibFrontierTests.Algorithms.Lean.LCP.MurtyLemkeTrap
