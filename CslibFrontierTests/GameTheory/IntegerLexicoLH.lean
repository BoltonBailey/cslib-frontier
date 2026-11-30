/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Algorithms.Lean.Simplex.IntegerTableau
public import CslibFrontier.GameTheory.Bimatrix.LexicoLemkeHowson
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Checked tests for exact integer pivoting and lexicographic Lemke–Howson

Non-vacuous checked witnesses exercising `IntegerTableau` and `LexicoLemkeHowson` against
[vonStengel2007], Sections 3.5–3.6 and Exercises 3.7–3.10:

1. **Integer tableau pivoting on game (3.3)** ([vonStengel2007], eqs. (3.11)–(3.16), Exercise 3.8):
   reproduces exact intermediate tableaux (3.13) (`detVal = 6`) and (3.16) (`detVal = 16`), exact
   divisibility, and exact involution back to (3.11).
2. **Exercise 3.7 (p. 78)**: traces integer pivoting on player 2's system `r + A y = 1` for (3.3),
   obtaining vertex `p = (0, 1/6)` and then `q = (1/12, 1/6)`, matching `lexLHRun` for missing
   label `1` (`k = 2` in 1-based numbering) returning `((0, 1/3, 2/3), (1/3, 2/3))`.
3. **Exercise 3.9 (p. 78) on degenerate game (3.18)**: verifies degeneracy of `(3.18)`, proves the
   algebraic failure of naive Lemke–Howson at `(a, p)` when label `5` is dropped first, and checks
   that `lexLHRun` terminates with exact rational Nash equilibria for all five missing labels.
4. **Exercise 3.10 (p. 78) and arbitrary rational games**: checks `lexLHOfInt` on the maximally
   degenerate zero game `0` and `lexLHOfRat` on a signed rational Matching Pennies game.
-/

public section

namespace CslibFrontierTests.GameTheory.IntegerLexicoLH

open Cslib.Algorithms.Lean.Simplex Cslib.GameTheory Cslib.GameTheory.BimatrixGame Matrix

/-! ### 1. Integer pivoting trace (3.11)–(3.16) and Exercise 3.7 on game (3.3) -/

/-- Payoff matrix `A` of von Stengel's `3 × 2` game (3.3). -/
abbrev stengelA : Matrix (Fin 3) (Fin 2) ℤ := !![3, 3; 2, 5; 0, 6]

/-- Payoff matrix `B` of von Stengel's `3 × 2` game (3.3). -/
abbrev stengelB : Matrix (Fin 3) (Fin 2) ℤ := !![3, 2; 2, 6; 3, 1]

/-- Initial tableau (3.11) for `Bᵀ x + s = 1`. -/
abbrev tabP0 : IntegerTableau 2 (Fin 3 ⊕ Fin 2) :=
  IntegerTableau.init (lexLHMatP stengelB) 1 Sum.inr

/-- Tableau (3.13) after entering `x_2` (`Sum.inl 1`) and leaving `s_5` (`row 1`). -/
abbrev tabP1 : IntegerTableau 2 (Fin 3 ⊕ Fin 2) := tabP0.pivot 1 (.inl 1)

/-- Tableau (3.16) after entering `x_3` (`Sum.inl 2`) and leaving `s_4` (`row 0`). -/
abbrev tabP2 : IntegerTableau 2 (Fin 3 ⊕ Fin 2) := tabP1.pivot 0 (.inl 2)

/-- Exact match with tableau (3.13) (`detVal = 6`, rows `14 x₁ + 16 x₃ + 6 s₄ - 2 s₅ = 4` and
`2 x₁ + 6 x₂ + x₃ + s₅ = 1`). -/
theorem stengel_tableau_313 :
    tabP0.lexMinRatioRow? Sum.inr (.inl 1) = some 1 ∧
      tabP1.detVal = 6 ∧
      tabP1.rhs 0 = 4 ∧ tabP1.rhs 1 = 1 ∧
      tabP1.mat 0 (.inl 0) = 14 ∧ tabP1.mat 0 (.inl 1) = 0 ∧ tabP1.mat 0 (.inl 2) = 16 ∧
      tabP1.mat 0 (.inr 0) = 6 ∧ tabP1.mat 0 (.inr 1) = -2 ∧
      tabP1.mat 1 (.inl 0) = 2 ∧ tabP1.mat 1 (.inl 1) = 6 ∧ tabP1.mat 1 (.inl 2) = 1 ∧
      tabP1.mat 1 (.inr 0) = 0 ∧ tabP1.mat 1 (.inr 1) = 1 := by
  decide

/-- Exact match with tableau (3.16) (`detVal = 16`, rows `14 x₁ + 16 x₃ + 6 s₄ - 2 s₅ = 4` and
`3 x₁ + 16 x₂ - s₄ + 3 s₅ = 2`, basic solution `x = (0, 1/8, 1/4)`). -/
theorem stengel_tableau_316 :
    tabP1.lexMinRatioRow? Sum.inr (.inl 2) = some 0 ∧
      tabP2.detVal = 16 ∧
      tabP2.rhs 0 = 4 ∧ tabP2.rhs 1 = 2 ∧
      tabP2.mat 0 (.inl 0) = 14 ∧ tabP2.mat 0 (.inl 1) = 0 ∧ tabP2.mat 0 (.inl 2) = 16 ∧
      tabP2.mat 0 (.inr 0) = 6 ∧ tabP2.mat 0 (.inr 1) = -2 ∧
      tabP2.mat 1 (.inl 0) = 3 ∧ tabP2.mat 1 (.inl 1) = 16 ∧ tabP2.mat 1 (.inl 2) = 0 ∧
      tabP2.mat 1 (.inr 0) = -1 ∧ tabP2.mat 1 (.inr 1) = 3 ∧
      tabP2.basicSolRat (.inl 0) = 0 ∧
      tabP2.basicSolRat (.inl 1) = 1 / 8 ∧
      tabP2.basicSolRat (.inl 2) = 1 / 4 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · have hf :
        ((List.finRange 2).find? fun i => decide (tabP2.basis i = .inl 0)) = none := by decide
    rw [IntegerTableau.basicSolRat, hf]
  · have hf :
        ((List.finRange 2).find? fun i => decide (tabP2.basis i = .inl 1)) = some 1 := by decide
    have hr : tabP2.rhs 1 = 2 := by decide
    have hd : tabP2.detVal = 16 := by decide
    rw [IntegerTableau.basicSolRat, hf]; simp only [hr, hd]; norm_num
  · have hf :
        ((List.finRange 2).find? fun i => decide (tabP2.basis i = .inl 2)) = some 0 := by decide
    have hr : tabP2.rhs 0 = 4 := by decide
    have hd : tabP2.detVal = 16 := by decide
    rw [IntegerTableau.basicSolRat, hf]; simp only [hr, hd]; norm_num

/-- Concrete check of `lexPivot_involutive`: pivoting `s_5` back into (3.13) restores (3.11). -/
theorem stengel_pivot_involution :
    tabP1.lexMinRatioRow? Sum.inr (.inr 1) = some 1 ∧
      tabP1.pivot 1 (.inr 1) = tabP0 := by
  have h0 : tabP0.IsValid (lexLHMatP stengelB) 1 :=
    IntegerTableau.isValid_init (lexLHMatP_submatrix_inr stengelB)
  have hlex0 : tabP0.IsLexFeasible Sum.inr :=
    IntegerTableau.isLexFeasible_init (lexLHMatP_submatrix_inr stengelB) (fun _ => zero_le_one)
  exact h0.lexPivot_involutive (lexLHMatP_submatrix_inr stengelB) hlex0 (.inl 1)
    stengel_tableau_313.1

/-- **Exercise 3.7** ([vonStengel2007], p. 78): integer pivoting on `r + A y = 1` for game (3.3),
entering `y_5` (`Sum.inr 1`) to reach vertex `p = (0, 1/6)` and then entering `y_4` (`Sum.inr 0`)
to reach vertex `q = (1/12, 1/6)`. -/
abbrev tabQ0 : IntegerTableau 3 (Fin 3 ⊕ Fin 2) :=
  IntegerTableau.init (lexLHMatQ stengelA) 1 Sum.inl

abbrev tabQ1 : IntegerTableau 3 (Fin 3 ⊕ Fin 2) := tabQ0.pivot 2 (.inr 1)

abbrev tabQ2 : IntegerTableau 3 (Fin 3 ⊕ Fin 2) := tabQ1.pivot 1 (.inr 0)

theorem exercise_3_7_trace_Q :
    tabQ0.lexMinRatioRow? Sum.inl (.inr 1) = some 2 ∧
      tabQ1.detVal = 6 ∧
      tabQ1.basicSolRat (.inr 0) = 0 ∧ tabQ1.basicSolRat (.inr 1) = 1 / 6 ∧
      tabQ1.lexMinRatioRow? Sum.inl (.inr 0) = some 1 ∧
      tabQ2.detVal = 12 ∧
      tabQ2.basicSolRat (.inr 0) = 1 / 12 ∧ tabQ2.basicSolRat (.inr 1) = 1 / 6 := by
  refine ⟨by decide, by decide, ?_, ?_, by decide, by decide, ?_, ?_⟩
  · have hf :
        ((List.finRange 3).find? fun i => decide (tabQ1.basis i = .inr 0)) = none := by decide
    rw [IntegerTableau.basicSolRat, hf]
  · have hf :
        ((List.finRange 3).find? fun i => decide (tabQ1.basis i = .inr 1)) = some 2 := by decide
    have hr : tabQ1.rhs 2 = 1 := by decide
    have hd : tabQ1.detVal = 6 := by decide
    rw [IntegerTableau.basicSolRat, hf]; simp only [hr, hd]; norm_num
  · have hf :
        ((List.finRange 3).find? fun i => decide (tabQ2.basis i = .inr 0)) = some 1 := by decide
    have hr : tabQ2.rhs 1 = 1 := by decide
    have hd : tabQ2.detVal = 12 := by decide
    rw [IntegerTableau.basicSolRat, hf]; simp only [hr, hd]; norm_num
  · have hf :
        ((List.finRange 3).find? fun i => decide (tabQ2.basis i = .inr 1)) = some 2 := by decide
    have hr : tabQ2.rhs 2 = 2 := by decide
    have hd : tabQ2.detVal = 12 := by decide
    rw [IntegerTableau.basicSolRat, hf]; simp only [hr, hd]; norm_num

/-- Standalone `lexLHTableaux` and `lexLHRun` on game (3.3): missing label `2` (`Sum.inl 1`)
reaches `(tabP2, tabQ2)` and rescales to `((0, 1/3, 2/3), (1/3, 2/3))`, while missing label `1`
(`Sum.inl 0`) reaches the pure equilibrium `((1, 0, 0), (1, 0))`. -/
theorem stengel_lexLHTableaux_label1 :
    lexLHTableaux stengelA stengelB (.inl 1) = some (tabP2, tabQ2) := by
  have h1 : tabP0.lexMinRatioRow? Sum.inr (.inl 1) = some 1 := by decide
  have h2 : tabQ0.lexMinRatioRow? Sum.inl (.inr 1) = some 2 := by decide
  have h3 : tabP1.lexMinRatioRow? Sum.inr (.inl 2) = some 0 := by decide
  have h4 : tabQ1.lexMinRatioRow? Sum.inl (.inr 0) = some 1 := by decide
  have hb1 : tabP0.basis 1 = .inr 1 := by decide
  have hb2 : tabQ0.basis 2 = .inl 2 := by decide
  have hb3 : tabP1.basis 0 = .inr 0 := by decide
  have hb4 : tabQ1.basis 1 = .inl 1 := by decide
  change lexLHLoop (.inl 1) 101 tabP0 tabQ0 false (.inl 1) = some (tabP2, tabQ2)
  rw [lexLHLoop, h1]; dsimp only; rw [hb1, ite_eq_right (by decide)]
  rw [lexLHLoop, h2]; dsimp only; rw [hb2, ite_eq_right (by decide)]
  rw [lexLHLoop, h3]; dsimp only; rw [hb3, ite_eq_right (by decide)]
  rw [lexLHLoop, h4]; dsimp only; rw [hb4, ite_eq_left rfl]

theorem stengel_lexLHRun_label1 :
    lexLHRun stengelA stengelB (.inl 1) = some (![0, 1 / 3, 2 / 3], ![1 / 3, 2 / 3]) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hx0, hx1, hx2⟩ := stengel_tableau_316
  obtain ⟨-, -, -, -, -, -, hy0, hy1⟩ := exercise_3_7_trace_Q
  rw [lexLHRun, stengel_lexLHTableaux_label1, Option.map_some]
  congr 1
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · fin_cases i <;>
      dsimp only [extractRatStrategies] <;>
      norm_num [Fin.sum_univ_three, hx0, hx1, hx2]
  · fin_cases j <;>
      dsimp only [extractRatStrategies] <;>
      norm_num [Fin.sum_univ_two, hy0, hy1]

theorem stengel_lexLHRun_label0 :
    lexLHRun stengelA stengelB (.inl 0) = some (![1, 0, 0], ![1, 0]) := by
  have h1 : tabP0.lexMinRatioRow? Sum.inr (.inl 0) = some 0 := by decide
  have hb1 : tabP0.basis 0 = .inr 0 := by decide
  have h2 : tabQ0.lexMinRatioRow? Sum.inl (.inr 0) = some 0 := by decide
  have hb2 : tabQ0.basis 0 = .inl 0 := by decide
  have htab : lexLHTableaux stengelA stengelB (.inl 0) =
      some (tabP0.pivot 0 (.inl 0), tabQ0.pivot 0 (.inr 0)) := by
    change lexLHLoop (.inl 0) 101 tabP0 tabQ0 false (.inl 0) = _
    rw [lexLHLoop, h1]; dsimp only; rw [hb1, ite_eq_right (by decide)]
    rw [lexLHLoop, h2]; dsimp only; rw [hb2, ite_eq_left rfl]
  have hx0 : (tabP0.pivot 0 (.inl 0)).basicSolRat (.inl 0) = 1 / 3 := by
    have hf : ((List.finRange 2).find? fun i =>
        decide ((tabP0.pivot 0 (.inl 0)).basis i = .inl 0)) = some 0 := by decide
    have hr : (tabP0.pivot 0 (.inl 0)).rhs 0 = 1 := by decide
    have hd : (tabP0.pivot 0 (.inl 0)).detVal = 3 := by decide
    rw [IntegerTableau.basicSolRat, hf]; simp only [hr, hd]; norm_num
  have hx1 : (tabP0.pivot 0 (.inl 0)).basicSolRat (.inl 1) = 0 := by
    have hf : ((List.finRange 2).find? fun i =>
        decide ((tabP0.pivot 0 (.inl 0)).basis i = .inl 1)) = none := by decide
    rw [IntegerTableau.basicSolRat, hf]
  have hx2 : (tabP0.pivot 0 (.inl 0)).basicSolRat (.inl 2) = 0 := by
    have hf : ((List.finRange 2).find? fun i =>
        decide ((tabP0.pivot 0 (.inl 0)).basis i = .inl 2)) = none := by decide
    rw [IntegerTableau.basicSolRat, hf]
  have hy0 : (tabQ0.pivot 0 (.inr 0)).basicSolRat (.inr 0) = 1 / 3 := by
    have hf : ((List.finRange 3).find? fun i =>
        decide ((tabQ0.pivot 0 (.inr 0)).basis i = .inr 0)) = some 0 := by decide
    have hr : (tabQ0.pivot 0 (.inr 0)).rhs 0 = 1 := by decide
    have hd : (tabQ0.pivot 0 (.inr 0)).detVal = 3 := by decide
    rw [IntegerTableau.basicSolRat, hf]; simp only [hr, hd]; norm_num
  have hy1 : (tabQ0.pivot 0 (.inr 0)).basicSolRat (.inr 1) = 0 := by
    have hf : ((List.finRange 3).find? fun i =>
        decide ((tabQ0.pivot 0 (.inr 0)).basis i = .inr 1)) = none := by decide
    rw [IntegerTableau.basicSolRat, hf]
  rw [lexLHRun, htab, Option.map_some]
  congr 1
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · fin_cases i <;>
      dsimp only [extractRatStrategies] <;>
      norm_num [Fin.sum_univ_three, hx0, hx1, hx2]
  · fin_cases j <;>
      dsimp only [extractRatStrategies] <;>
      norm_num [Fin.sum_univ_two, hy0, hy1]

/-! ### 2. Exercise 3.9: degenerate game (3.18) and naive LH failure vs. lexicographic LH -/

/-- Payoff matrix `B` of the degenerate `3 × 2` game (3.18) (`b₁₅ = 3` instead of `2`). -/
abbrev degenB : Matrix (Fin 3) (Fin 2) ℤ := !![3, 3; 2, 6; 3, 1]

/-- Real bimatrix game (3.18). -/
def degenGame : BimatrixGame (Fin 3) (Fin 2) :=
  ⟨stengelA.map Int.cast, degenB.map Int.cast⟩

/-- Game (3.18) is degenerate: playing pure row `0` makes player 2 indifferent between both columns
(`3 = 3`), giving `2 > 1` pure best responses. -/
theorem degenGame_not_isNondegenerate : ¬ degenGame.IsNondegenerate := by
  intro hnd
  have h1 := (isNondegenerate_iff.1 hnd).1 (Pi.single 0 1) (isMixedStrategy_single 0)
  have hall : {j | degenGame.IsPureBestResponse₂ (Pi.single (0 : Fin 3) (1 : ℝ)) j} = Set.univ :=
    Set.eq_univ_of_forall fun j => isPureBestResponse₂_iff.2 fun j' => by
      fin_cases j <;> fin_cases j' <;>
        norm_num [degenGame, degenB, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have hsupp : Function.support (Pi.single (0 : Fin 3) (1 : ℝ)) = {0} :=
    Pi.support_single_of_ne one_ne_zero
  rw [hall, hsupp, Set.ncard_univ, Set.ncard_singleton, Nat.card_eq_fintype_card,
    Fintype.card_fin] at h1
  omega

/-- **Exercise 3.9** ([vonStengel2007], pp. 65–66, 78): in game (3.18), vertex `a = (1/3, 0, 0)` of
`P` carries four labels `{2, 3, 4, 5}` (degeneracy). If naive LH for missing label `1` (`Sum.inl 0`)
drops label `5` (`Sum.inr 1`) in `Q` to reach `p = (0, 1/6)` (labels `{3, 4}`), then label `3`
(`Sum.inl 2`) is duplicate, yet neither edge of `P` leaving `a` off facet `3` — towards
`d = (0, 1/8, 1/4)` or `e = (0, 0, 1/3)` — yields a `1`-almost completely labelled pair with `p`
(label `2` = `Sum.inl 1` is missing at `(d, p)` and label `5` = `Sum.inr 1` is missing at `(e, p)`).
-/
theorem exercise_3_9_naive_lh_fails :
    let a : Fin 3 → ℝ := ![1 / 3, 0, 0]
    let d : Fin 3 → ℝ := ![0, 1 / 8, 1 / 4]
    let e : Fin 3 → ℝ := ![0, 0, 1 / 3]
    let p : Fin 2 → ℝ := ![0, 1 / 6]
    (Sum.inl 1 ∈ tightRows degenGame.matP (rhsP (Fin 3) (Fin 2)) a ∧
     Sum.inl 2 ∈ tightRows degenGame.matP (rhsP (Fin 3) (Fin 2)) a ∧
     Sum.inr 0 ∈ tightRows degenGame.matP (rhsP (Fin 3) (Fin 2)) a ∧
     Sum.inr 1 ∈ tightRows degenGame.matP (rhsP (Fin 3) (Fin 2)) a) ∧
    (Sum.inl 1 ∉ tightRows degenGame.matP (rhsP (Fin 3) (Fin 2)) d ∧
     Sum.inl 1 ∉ tightRows degenGame.matQ (rhsQ (Fin 3) (Fin 2)) p) ∧
    (Sum.inr 1 ∉ tightRows degenGame.matP (rhsP (Fin 3) (Fin 2)) e ∧
     Sum.inr 1 ∉ tightRows degenGame.matQ (rhsQ (Fin 3) (Fin 2)) p) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [Matrix.mem_tightRows, matP_mulVec_inl, matP_mulVec_inr, matQ_mulVec_inl,
      matQ_mulVec_inr, rhsP_inl, rhsP_inr, rhsQ_inl, rhsQ_inr] <;>
    norm_num [degenGame, stengelA, degenB, Matrix.mulVec, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_three]

/-- In contrast, lexicographic integer Lemke–Howson (`lexLHRun`) resolves degeneracy on (3.18) and
terminates with an exact rational Nash equilibrium for every missing label `k : Fin 3 ⊕ Fin 2`. -/
theorem degen318_lexLHRun_all_labels (k : Fin 3 ⊕ Fin 2) :
    ∃ x y, lexLHRun stengelA degenB k = some (x, y) ∧
      degenGame.IsNash (fun i => (x i : ℝ)) (fun j => (y j : ℝ)) := by
  refine lexLHRun_isNash (A := stengelA) (B := degenB)
    (fun i j => by fin_cases i <;> fin_cases j <;> decide)
    (fun j => by fin_cases j <;> exact ⟨0, by decide⟩)
    (fun i j => by fin_cases i <;> fin_cases j <;> decide)
    (fun i => by fin_cases i <;> exact ⟨0, by decide⟩) k

/-- Concrete evaluation of `lexLHTableaux` and `lexLHRun` on degenerate game (3.18) for missing
label `1` (`Sum.inl 0`): lexicographic tie-breaking cleanly reaches an exact Nash equilibrium. -/
theorem degen318_lexLHRun_label0 :
    (lexLHTableaux stengelA degenB (.inl 0)).isSome = true := by
  decide

/-! ### 3. Exercise 3.10: maximally degenerate zero game and signed rational Matching Pennies -/

/-- `lexLHOfInt` succeeds on the maximally degenerate `2 × 2` zero game. -/
theorem zeroGame_lexLHOfInt :
    ∃ x y, lexLHOfInt (0 : Matrix (Fin 2) (Fin 2) ℤ) 0 (.inl 0) = some (x, y) ∧
      (BimatrixGame.mk ((0 : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast)
        ((0 : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast)).IsNash
        (fun i => (x i : ℝ)) (fun j => (y j : ℝ)) :=
  lexLHOfInt_isNash 0 0 (.inl 0)

/-- Signed rational Matching Pennies with non-integer and negative payoffs. -/
abbrev ratPenniesA : Matrix (Fin 2) (Fin 2) ℚ := !![1 / 2, -1 / 3; -1 / 3, 1 / 2]
abbrev ratPenniesB : Matrix (Fin 2) (Fin 2) ℚ := !![-1 / 2, 1 / 3; 1 / 3, -1 / 2]

/-- `lexLHOfRat` clears denominators, shifts positive, and terminates with an exact rational Nash
equilibrium of signed rational Matching Pennies. -/
theorem ratPennies_lexLHOfRat :
    ∃ x y, lexLHOfRat ratPenniesA ratPenniesB (.inl 0) = some (x, y) ∧
      (BimatrixGame.mk (ratPenniesA.map Rat.cast) (ratPenniesB.map Rat.cast)).IsNash
        (fun i => (x i : ℝ)) (fun j => (y j : ℝ)) :=
  lexLHOfRat_isNash ratPenniesA ratPenniesB (.inl 0)

end CslibFrontierTests.GameTheory.IntegerLexicoLH
