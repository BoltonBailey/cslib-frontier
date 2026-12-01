/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Bimatrix.CostGame
public import CslibFrontier.GameTheory.Bimatrix.FNP
public import CslibFrontier.GameTheory.Bimatrix.ZeroSum
public import CslibFrontier.GameTheory.Strategic.ApproxNash
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.GameTheory.Bimatrix.PPAD
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduction from general two-player games to three-player zero-sum games

While two-player zero-sum games reduce to linear programming
(`CslibFrontier/GameTheory/Bimatrix/ZeroSum.lean`), adding a third player restores the full
generality of two-player strategic games ([TardosVazirani2007], Exercise 1.3, p. 26). Given any
two-player bimatrix game `G = (A, B)` on `M × N`, adjoining a dummy third player with a single
pure strategy `PUnit.unit` and payoff `-(A_{ij} + B_{ij})` yields a three-player zero-sum game
`G.toThreePlayerZeroSum` whose costs always sum to `0` (`toThreePlayerZeroSum_isZeroSum`).

This module establishes both the exact game-theoretic equilibrium correspondence over `ℝ` and a
native multi-tape Turing-machine polynomial-time search reduction on rational payoff encodings:

1. **General zero-sum strategic games (`CostGame.IsZeroSum`)**: a strategic game is zero-sum when
   `G.socialCost s = 0` for every pure profile `s`. For bimatrix games, this agrees with
   `BimatrixGame.IsZeroSum` (`BimatrixGame.isZeroSum_iff_toCostGame_isZeroSum`).
2. **Game-theoretic bijection (`BimatrixGame.toThreePlayerZeroSum`)**:
   * Exact mixed Nash equilibria of `G.toThreePlayerZeroSum` correspond bijectively to Nash
     equilibria of `G` (`isNash_iff_isMixedNash_toThreePlayerZeroSum`,
     `isMixedNash_toThreePlayerZeroSum_iff`).
   * Pure Nash equilibria and `ε`-approximate mixed Nash equilibria correspond identically
     (`isPureNash_toThreePlayerZeroSum_iff`,
     `isApproxNash_iff_isApproxMixedNash_toThreePlayerZeroSum`).
3. **Polynomial-time search reduction (`ThreePlayerZeroSumCode`)**:
   * `ThreePlayerZeroSumCode` encodes arbitrary finite `m × n × k` three-player rational zero-sum
     games `(matA, matB, matC)` (`A_{ijk} + B_{ijk} + C_{ijk} = 0`) under `encThreePlayerZeroSum`,
     with rational Nash search problem `ThreePlayerZeroSumCode.RationalNashSearch`.
   * `BimatrixCode.toThreePlayerZeroSumCode` maps any `m × n` bimatrix code to an `m × n × 1`
     zero-sum three-player code in polynomial time, and witness projection extracts `(x, y)` from
     `(x, y, z)` in polynomial time, yielding
     `Cslib.Complexity.SearchReducible encBimatrix encThreePlayerZeroSum
       BimatrixCode.RationalNashSearch ThreePlayerZeroSumCode.RationalNashSearch`
     (`searchReducible_bimatrixRationalNash_threePlayerZeroSum`).

## Main definitions

* `Cslib.GameTheory.CostGame.IsZeroSum`: `∀ s, G.socialCost s = 0`.
* `Cslib.GameTheory.BimatrixGame.ThreePlayerStrategy`,
  `Cslib.GameTheory.BimatrixGame.toThreePlayerZeroSum`,
  `Cslib.GameTheory.BimatrixGame.threePlayerProfile`: lifting a bimatrix game and its strategies
  to a three-player zero-sum `CostGame` on `Fin 3`.
* `Cslib.GameTheory.ThreePlayerStrategyTriple`, `Cslib.GameTheory.encThreePlayerWitness`:
  encoded rational strategy triple `((x, y), z)`.
* `Cslib.GameTheory.ThreePlayerZeroSumCode`, `Cslib.GameTheory.encThreePlayerZeroSum`:
  encoded rational `m × n × k` three-player zero-sum game.
* `Cslib.GameTheory.BimatrixCode.RationalNashSearch`,
  `Cslib.GameTheory.ThreePlayerZeroSumCode.RationalNashSearch`: exact rational Nash equilibrium
  search relations.
* `Cslib.GameTheory.BimatrixCode.toThreePlayerZeroSumCode`: polynomial-time embedding of a
  bimatrix game code into a three-player zero-sum code.

## Main results

* `Cslib.GameTheory.BimatrixGame.isZeroSum_iff_toCostGame_isZeroSum`: bridge with
  `BimatrixGame.IsZeroSum`.
* `Cslib.GameTheory.BimatrixGame.toThreePlayerZeroSum_isZeroSum`: `G.toThreePlayerZeroSum` is
  zero-sum.
* `Cslib.GameTheory.BimatrixGame.isNash_iff_isMixedNash_toThreePlayerZeroSum`,
  `Cslib.GameTheory.BimatrixGame.isMixedNash_toThreePlayerZeroSum_iff`,
  `Cslib.GameTheory.BimatrixGame.isPureNash_toThreePlayerZeroSum_iff`,
  `Cslib.GameTheory.BimatrixGame.isApproxNash_iff_isApproxMixedNash_toThreePlayerZeroSum`:
  exact equilibrium correspondence ([TardosVazirani2007], Exercise 1.3, p. 26).
* `Cslib.GameTheory.BimatrixCode.rationalNashSearch_isTotalSearch`: totality of rational bimatrix
  Nash search.
* `Cslib.GameTheory.searchReducible_bimatrixRationalNash_threePlayerZeroSum`: polynomial-time
  search reduction from two-player rational Nash to three-player zero-sum rational Nash
  ([TardosVazirani2007], Exercise 1.3, p. 26).

## References

* [É. Tardos and V. V. Vazirani, *Basic Solution Concepts and Computational Issues*, Chapter 1 of
  *Algorithmic Game Theory*][TardosVazirani2007], Exercise 1.3, p. 26.
-/

public section

namespace Cslib.GameTheory

open Finset Function Matrix Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Section 1: General zero-sum cost games and the three-player lifting -/

/-- A strategic cost game `G` is **zero-sum** if the players' costs (equivalently payoffs) sum to
`0` at every pure strategy profile ([TardosVazirani2007], Exercise 1.3, p. 26). -/
@[expose] def CostGame.IsZeroSum {ι : Type*} {S : ι → Type*} [Fintype ι] (G : CostGame ι S) :
    Prop :=
  ∀ s : ∀ i, S i, G.socialCost s = 0

namespace BimatrixGame

universe u v

variable {M : Type u} {N : Type v}

/-- For a two-player bimatrix game, `BimatrixGame.IsZeroSum` (`B = -A`) agrees with
`CostGame.IsZeroSum` on `G.toCostGame`. -/
theorem isZeroSum_iff_toCostGame_isZeroSum (G : BimatrixGame M N) :
    G.IsZeroSum ↔ G.toCostGame.IsZeroSum := by
  constructor
  · intro h s
    rw [BimatrixGame.IsZeroSum] at h
    simp only [CostGame.socialCost, Fintype.sum_bool, toCostGame, h, Matrix.neg_apply, neg_neg]
    ring
  · intro h
    rw [BimatrixGame.IsZeroSum]
    ext i j
    have hs := h (fun | false => ULift.up i | true => ULift.up j)
    simp only [CostGame.socialCost, Fintype.sum_bool, toCostGame] at hs
    simp only [Matrix.neg_apply]
    linarith

/-- Strategy sets of the three-player zero-sum lifting of a bimatrix game on `M × N`: player `0`
has row strategies `M`, player `1` has column strategies `N`, and player `2` has a single dummy
strategy `PUnit.unit`. -/
abbrev ThreePlayerStrategy (M : Type u) (N : Type v) : Fin 3 → Type (max u v)
  | 0 => ULift.{v} M
  | 1 => ULift.{u} N
  | 2 => PUnit.{max u v + 1}

instance instFintypeThreePlayerStrategy [Fintype M] [Fintype N] (k : Fin 3) :
    Fintype (ThreePlayerStrategy M N k) :=
  match k with
  | 0 => inferInstanceAs (Fintype (ULift.{v} M))
  | 1 => inferInstanceAs (Fintype (ULift.{u} N))
  | 2 => inferInstanceAs (Fintype PUnit.{max u v + 1})

instance instNonemptyThreePlayerStrategy [Nonempty M] [Nonempty N] (k : Fin 3) :
    Nonempty (ThreePlayerStrategy M N k) :=
  match k with
  | 0 => inferInstanceAs (Nonempty (ULift.{v} M))
  | 1 => inferInstanceAs (Nonempty (ULift.{u} N))
  | 2 => ⟨PUnit.unit⟩

/-- Three-player zero-sum lifting of a general bimatrix game `G = (A, B)` ([TardosVazirani2007],
Exercise 1.3, p. 26): players `0` and `1` pay `-A_{ij}` and `-B_{ij}`, and dummy player `2` pays
`A_{ij} + B_{ij}` (reward `-(A_{ij} + B_{ij})`). -/
@[expose] def toThreePlayerZeroSum (G : BimatrixGame M N) :
    CostGame (Fin 3) (ThreePlayerStrategy M N) where
  cost
    | 0 => fun s => -G.A (s 0).down (s 1).down
    | 1 => fun s => -G.B (s 0).down (s 1).down
    | 2 => fun s => G.A (s 0).down (s 1).down + G.B (s 0).down (s 1).down

/-- The lifted three-player game is always zero-sum. -/
theorem toThreePlayerZeroSum_isZeroSum (G : BimatrixGame M N) :
    G.toThreePlayerZeroSum.IsZeroSum := fun s => by
  simp only [CostGame.socialCost, Fin.sum_univ_three, toThreePlayerZeroSum]
  ring

/-- Lifting a pair of mixed strategies `(x, y)` to a three-player profile by assigning weight `1`
to player `2`'s unique strategy. -/
@[expose] def threePlayerProfile (x : M → ℝ) (y : N → ℝ) :
    ∀ k : Fin 3, ThreePlayerStrategy M N k → ℝ
  | 0 => fun a => x a.down
  | 1 => fun b => y b.down
  | 2 => fun _ => 1

@[simp]
theorem threePlayerProfile_zero (x : M → ℝ) (y : N → ℝ) (i : M) :
    threePlayerProfile x y 0 (ULift.up i) = x i := rfl

@[simp]
theorem threePlayerProfile_one (x : M → ℝ) (y : N → ℝ) (j : N) :
    threePlayerProfile x y 1 (ULift.up j) = y j := rfl

@[simp]
theorem threePlayerProfile_two (x : M → ℝ) (y : N → ℝ) (u : PUnit) :
    threePlayerProfile x y 2 u = 1 := rfl

/-- Pure Nash equilibria of `G.toThreePlayerZeroSum` correspond directly to pure Nash equilibria of
`G.toCostGame`. -/
theorem isPureNash_toThreePlayerZeroSum_iff (G : BimatrixGame M N)
    (s : ∀ k : Fin 3, ThreePlayerStrategy M N k) :
    G.toThreePlayerZeroSum.IsPureNash s ↔
      G.toCostGame.IsPureNash (fun | false => s 0 | true => s 1) := by
  constructor
  · intro h b a
    cases b
    · simpa [toThreePlayerZeroSum, toCostGame] using h 0 a
    · simpa [toThreePlayerZeroSum, toCostGame] using h 1 a
  · intro h k a
    fin_cases k
    · simpa [toThreePlayerZeroSum, toCostGame] using h false a
    · simpa [toThreePlayerZeroSum, toCostGame] using h true a
    · cases a
      have hu : s 2 = PUnit.unit := Subsingleton.elim _ _
      rw [← hu, Function.update_eq_self]

section Mixed

private theorem sum_threePlayerStrategy_zero [Fintype M] (f : ThreePlayerStrategy M N 0 → ℝ) :
    ∑ a, f a = ∑ i : M, f (ULift.up i) :=
  Fintype.sum_equiv Equiv.ulift _ _ fun _ => rfl

private theorem sum_threePlayerStrategy_one [Fintype N] (f : ThreePlayerStrategy M N 1 → ℝ) :
    ∑ b, f b = ∑ j : N, f (ULift.up j) :=
  Fintype.sum_equiv Equiv.ulift _ _ fun _ => rfl

private theorem sum_threePlayerStrategy_two (f : ThreePlayerStrategy M N 2 → ℝ) :
    ∑ u, f u = f PUnit.unit := by
  simp

theorem isMixedStrategy_threePlayerProfile_zero_iff [Fintype M] {x : M → ℝ} {y : N → ℝ} :
    IsMixedStrategy (threePlayerProfile x y 0) ↔ IsMixedStrategy x := by
  rw [isMixedStrategy_iff, isMixedStrategy_iff, sum_threePlayerStrategy_zero]
  exact and_congr ⟨fun h i => h (ULift.up i), fun h a => h a.down⟩ Iff.rfl

theorem isMixedStrategy_threePlayerProfile_one_iff [Fintype N] {x : M → ℝ} {y : N → ℝ} :
    IsMixedStrategy (threePlayerProfile x y 1) ↔ IsMixedStrategy y := by
  rw [isMixedStrategy_iff, isMixedStrategy_iff, sum_threePlayerStrategy_one]
  exact and_congr ⟨fun h j => h (ULift.up j), fun h b => h b.down⟩ Iff.rfl

theorem isMixedStrategy_threePlayerProfile_two (x : M → ℝ) (y : N → ℝ) :
    IsMixedStrategy (threePlayerProfile x y 2) := by
  rw [isMixedStrategy_iff, sum_threePlayerStrategy_two]
  exact ⟨fun _ => zero_le_one, rfl⟩

variable [Fintype M] [Fintype N]

/-- Any mixed strategy profile `p` of `G.toThreePlayerZeroSum` is of the form
`threePlayerProfile x y`. -/
theorem eq_threePlayerProfile_of_isMixedStrategy
    {p : ∀ k : Fin 3, ThreePlayerStrategy M N k → ℝ}
    (hp : ∀ k : Fin 3, IsMixedStrategy (p k)) :
    p = threePlayerProfile (fun i => p 0 (ULift.up i)) (fun j => p 1 (ULift.up j)) := by
  have h2 : p 2 PUnit.unit = 1 := by
    have hsum := (hp 2).sum_eq_one
    rwa [sum_threePlayerStrategy_two] at hsum
  funext k a
  fin_cases k
  · rfl
  · rfl
  · cases a
    exact h2

theorem deviationCost_toThreePlayerZeroSum_zero (G : BimatrixGame M N) {x : M → ℝ} (y : N → ℝ)
    (hx : ∑ i, x i = 1) (i : M) :
    G.toThreePlayerZeroSum.deviationCost (threePlayerProfile x y) 0 (ULift.up i) =
      -(G.A *ᵥ y) i := by
  have hp : ∀ k : Fin 3, k ≠ 1 → ∑ a, threePlayerProfile x y k a = 1 := by
    intro k hk
    fin_cases k
    · rwa [sum_threePlayerStrategy_zero]
    · exact absurd rfl hk
    · rw [sum_threePlayerStrategy_two]; rfl
  rw [CostGame.deviationCost_def]
  calc ∑ s, productWeight (threePlayerProfile x y) s *
        G.toThreePlayerZeroSum.cost 0 (update s 0 (ULift.up i))
      = ∑ s, productWeight (threePlayerProfile x y) s *
          (fun c : ThreePlayerStrategy M N 1 => -G.A i c.down) (s 1) :=
        sum_congr rfl fun s _ => by
          simp only [toThreePlayerZeroSum, update_self,
            update_of_ne (show (1 : Fin 3) ≠ 0 by decide)]
    _ = -(G.A *ᵥ y) i := by
        rw [sum_productWeight_mul_apply hp fun c : ThreePlayerStrategy M N 1 => -G.A i c.down,
          sum_threePlayerStrategy_one]
        simp only [threePlayerProfile_one, mulVec, dotProduct, ← sum_neg_distrib, mul_neg, mul_comm]

theorem deviationCost_toThreePlayerZeroSum_one (G : BimatrixGame M N) (x : M → ℝ) {y : N → ℝ}
    (hy : ∑ j, y j = 1) (j : N) :
    G.toThreePlayerZeroSum.deviationCost (threePlayerProfile x y) 1 (ULift.up j) =
      -(x ᵥ* G.B) j := by
  have hp : ∀ k : Fin 3, k ≠ 0 → ∑ a, threePlayerProfile x y k a = 1 := by
    intro k hk
    fin_cases k
    · exact absurd rfl hk
    · rwa [sum_threePlayerStrategy_one]
    · rw [sum_threePlayerStrategy_two]; rfl
  rw [CostGame.deviationCost_def]
  calc ∑ s, productWeight (threePlayerProfile x y) s *
        G.toThreePlayerZeroSum.cost 1 (update s 1 (ULift.up j))
      = ∑ s, productWeight (threePlayerProfile x y) s *
          (fun c : ThreePlayerStrategy M N 0 => -G.B c.down j) (s 0) :=
        sum_congr rfl fun s _ => by
          simp only [toThreePlayerZeroSum, update_self,
            update_of_ne (show (0 : Fin 3) ≠ 1 by decide)]
    _ = -(x ᵥ* G.B) j := by
        rw [sum_productWeight_mul_apply hp fun c : ThreePlayerStrategy M N 0 => -G.B c.down j,
          sum_threePlayerStrategy_zero]
        simp only [threePlayerProfile_zero, vecMul, dotProduct, ← sum_neg_distrib, mul_neg]

theorem expectedCost_toThreePlayerZeroSum_zero (G : BimatrixGame M N) {x : M → ℝ} (y : N → ℝ)
    (hx : ∑ i, x i = 1) :
    G.toThreePlayerZeroSum.expectedCost (threePlayerProfile x y) 0 = -G.payoff₁ x y := by
  rw [← G.toThreePlayerZeroSum.sum_mul_deviationCost_eq_expectedCost _
      (by rwa [sum_threePlayerStrategy_zero]), sum_threePlayerStrategy_zero]
  simp only [threePlayerProfile_zero, deviationCost_toThreePlayerZeroSum_zero G y hx,
    payoff₁_eq_dotProduct, dotProduct, mul_neg, sum_neg_distrib]

theorem expectedCost_toThreePlayerZeroSum_one (G : BimatrixGame M N) (x : M → ℝ) {y : N → ℝ}
    (hy : ∑ j, y j = 1) :
    G.toThreePlayerZeroSum.expectedCost (threePlayerProfile x y) 1 = -G.payoff₂ x y := by
  rw [← G.toThreePlayerZeroSum.sum_mul_deviationCost_eq_expectedCost _
      (by rwa [sum_threePlayerStrategy_one]), sum_threePlayerStrategy_one]
  simp only [threePlayerProfile_one, deviationCost_toThreePlayerZeroSum_one G x hy,
    payoff₂_eq_dotProduct, dotProduct, mul_neg, sum_neg_distrib]

private theorem deviationCost_toThreePlayerZeroSum_two_eq_expectedCost (G : BimatrixGame M N)
    (x : M → ℝ) (y : N → ℝ) (u : PUnit) :
    G.toThreePlayerZeroSum.deviationCost (threePlayerProfile x y) 2 u =
      G.toThreePlayerZeroSum.expectedCost (threePlayerProfile x y) 2 := by
  rw [CostGame.deviationCost_def, CostGame.expectedCost_def]
  refine sum_congr rfl fun s _ => ?_
  have hu : u = s 2 := Subsingleton.elim _ _
  rw [hu, update_eq_self]

/-- **Exact mixed Nash correspondence for `toThreePlayerZeroSum`** ([TardosVazirani2007],
Exercise 1.3, p. 26): `(x, y)` is a Nash equilibrium of `G` iff `threePlayerProfile x y` is a
mixed Nash equilibrium of the three-player zero-sum game `G.toThreePlayerZeroSum`. -/
theorem isNash_iff_isMixedNash_toThreePlayerZeroSum {G : BimatrixGame M N} {x : M → ℝ}
    {y : N → ℝ} :
    G.IsNash x y ↔ G.toThreePlayerZeroSum.IsMixedNash (threePlayerProfile x y) := by
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := isNash_iff.1 h
    have hx := h₁.isMixedStrategy
    have hy := h₂.isMixedStrategy
    refine ⟨fun k => ?_, fun k a => ?_⟩
    · fin_cases k
      · exact isMixedStrategy_threePlayerProfile_zero_iff.2 hx
      · exact isMixedStrategy_threePlayerProfile_one_iff.2 hy
      · exact isMixedStrategy_threePlayerProfile_two x y
    · fin_cases k
      · obtain ⟨i⟩ := a
        simp [expectedCost_toThreePlayerZeroSum_zero G y hx.sum_eq_one,
          deviationCost_toThreePlayerZeroSum_zero G y hx.sum_eq_one, h₁.le_payoff₁ i]
      · obtain ⟨j⟩ := a
        simp [expectedCost_toThreePlayerZeroSum_one G x hy.sum_eq_one,
          deviationCost_toThreePlayerZeroSum_one G x hy.sum_eq_one, h₂.le_payoff₂ j]
      · exact le_of_eq (deviationCost_toThreePlayerZeroSum_two_eq_expectedCost G x y a).symm
  · intro h
    have hx := isMixedStrategy_threePlayerProfile_zero_iff.1 (h.1 0)
    have hy := isMixedStrategy_threePlayerProfile_one_iff.1 (h.1 1)
    refine isNash_iff.2 ⟨isBestResponse₁_iff.2 ⟨hx, fun i hi => isPureBestResponse₁_iff.2
      fun i' => ?_⟩, isBestResponse₂_iff.2 ⟨hy, fun j hj => isPureBestResponse₂_iff.2
      fun j' => ?_⟩⟩
    · simpa [deviationCost_toThreePlayerZeroSum_zero G y hx.sum_eq_one] using
        (h.deviationCost_eq_of_pos 0 (a := ULift.up i) hi).trans_le (h.2 0 (ULift.up i'))
    · simpa [deviationCost_toThreePlayerZeroSum_one G x hy.sum_eq_one] using
        (h.deviationCost_eq_of_pos 1 (a := ULift.up j) hj).trans_le (h.2 1 (ULift.up j'))

/-- Every mixed Nash equilibrium `p` of `G.toThreePlayerZeroSum` projects directly to a Nash
equilibrium `(x, y)` of `G`. -/
theorem isMixedNash_toThreePlayerZeroSum_iff {G : BimatrixGame M N}
    {p : ∀ k : Fin 3, ThreePlayerStrategy M N k → ℝ} :
    G.toThreePlayerZeroSum.IsMixedNash p ↔
      G.IsNash (fun i => p 0 (ULift.up i)) (fun j => p 1 (ULift.up j)) ∧
        p 2 PUnit.unit = 1 := by
  constructor
  · intro hp
    have heq := eq_threePlayerProfile_of_isMixedStrategy hp.1
    have h2 : p 2 PUnit.unit = 1 := by
      have h := (hp.1 2).sum_eq_one
      rwa [sum_threePlayerStrategy_two] at h
    rw [heq] at hp
    exact ⟨isNash_iff_isMixedNash_toThreePlayerZeroSum.2 hp, h2⟩
  · rintro ⟨hG, h2⟩
    have hp : p = threePlayerProfile (fun i => p 0 (ULift.up i)) (fun j => p 1 (ULift.up j)) := by
      funext k a
      fin_cases k
      · rfl
      · rfl
      · cases a; exact h2
    rw [hp]
    exact isNash_iff_isMixedNash_toThreePlayerZeroSum.1 hG

/-- `ε`-approximate Nash equilibria (`ε ≥ 0`) also correspond identically between `G` and
`G.toThreePlayerZeroSum`. -/
theorem isApproxNash_iff_isApproxMixedNash_toThreePlayerZeroSum {G : BimatrixGame M N}
    {ε : ℝ} (hε : 0 ≤ ε) {x : M → ℝ} {y : N → ℝ} :
    G.IsApproxNash ε x y ↔
      G.toThreePlayerZeroSum.IsApproxMixedNash ε (threePlayerProfile x y) := by
  rw [G.isApproxNash_iff_isApproxMixedNash]
  constructor
  · rintro ⟨hmix, hbr⟩
    have hx := isMixedStrategy_profile_false_iff.1 (hmix false)
    have hy := isMixedStrategy_profile_true_iff.1 (hmix true)
    refine ⟨fun k => ?_, fun k a => ?_⟩
    · fin_cases k
      · exact isMixedStrategy_threePlayerProfile_zero_iff.2 hx
      · exact isMixedStrategy_threePlayerProfile_one_iff.2 hy
      · exact isMixedStrategy_threePlayerProfile_two x y
    · fin_cases k
      · obtain ⟨i⟩ := a
        change G.toThreePlayerZeroSum.expectedCost (threePlayerProfile x y) 0 ≤
          G.toThreePlayerZeroSum.deviationCost (threePlayerProfile x y) 0 (ULift.up i) + ε
        have h0 := hbr false (ULift.up i)
        rw [expectedCost_toCostGame_false G y hx.sum_eq_one,
          deviationCost_toCostGame_row G y hx.sum_eq_one] at h0
        rw [expectedCost_toThreePlayerZeroSum_zero G y hx.sum_eq_one,
          deviationCost_toThreePlayerZeroSum_zero G y hx.sum_eq_one]
        exact h0
      · obtain ⟨j⟩ := a
        change G.toThreePlayerZeroSum.expectedCost (threePlayerProfile x y) 1 ≤
          G.toThreePlayerZeroSum.deviationCost (threePlayerProfile x y) 1 (ULift.up j) + ε
        have h1 := hbr true (ULift.up j)
        rw [expectedCost_toCostGame_true G x hy.sum_eq_one,
          deviationCost_toCostGame_column G x hy.sum_eq_one] at h1
        rw [expectedCost_toThreePlayerZeroSum_one G x hy.sum_eq_one,
          deviationCost_toThreePlayerZeroSum_one G x hy.sum_eq_one]
        exact h1
      · change G.toThreePlayerZeroSum.expectedCost (threePlayerProfile x y) 2 ≤
          G.toThreePlayerZeroSum.deviationCost (threePlayerProfile x y) 2 a + ε
        rw [deviationCost_toThreePlayerZeroSum_two_eq_expectedCost G x y a]
        linarith
  · rintro ⟨hmix, hbr⟩
    have hx := isMixedStrategy_threePlayerProfile_zero_iff.1 (hmix 0)
    have hy := isMixedStrategy_threePlayerProfile_one_iff.1 (hmix 1)
    refine ⟨fun | false => isMixedStrategy_profile_false_iff.2 hx
                | true => isMixedStrategy_profile_true_iff.2 hy, fun b a => ?_⟩
    cases b <;> obtain ⟨k⟩ := a
    · have h0 := hbr 0 (ULift.up k)
      rw [expectedCost_toThreePlayerZeroSum_zero G y hx.sum_eq_one,
        deviationCost_toThreePlayerZeroSum_zero G y hx.sum_eq_one] at h0
      rw [expectedCost_toCostGame_false G y hx.sum_eq_one,
        deviationCost_toCostGame_row G y hx.sum_eq_one]
      exact h0
    · have h1 := hbr 1 (ULift.up k)
      rw [expectedCost_toThreePlayerZeroSum_one G x hy.sum_eq_one,
        deviationCost_toThreePlayerZeroSum_one G x hy.sum_eq_one] at h1
      rw [expectedCost_toCostGame_true G x hy.sum_eq_one,
        deviationCost_toCostGame_column G x hy.sum_eq_one]
      exact h1

end Mixed

end BimatrixGame

/-! ### Section 2: Encoded three-player zero-sum games and polynomial-time search reduction -/

/-- A rational mixed strategy triple `((x, y), z)` for a three-player game, nesting `StrategyPair`
for players 1 and 2 so witness extraction is a direct prefix projection. -/
@[ext]
structure ThreePlayerStrategyTriple where
  /-- Players 1 and 2's rational mixed strategy pair. -/
  pair : StrategyPair
  /-- Player 3's rational mixed strategy list. -/
  z : List ℚ
deriving DecidableEq, Repr

/-- Canonical binary encoding of a three-player rational strategy triple: framed `encWitness pair`
followed by unframed `encList encRat z`. -/
enc_structure encThreePlayerWitness : ThreePlayerStrategyTriple where
  pair : encWitness,
  z : (encList encRat)

/-- Encoding of a 3D rational payoff tensor `List (List (List ℚ))` via nested `encList` and
`encRat`. -/
abbrev encRatTensor : List (List (List ℚ)) ↪ List Bool :=
  encList (encList (encList encRat))

/-- An explicitly presented three-player rational payoff game `(matA, matB, matC)`. -/
@[ext]
structure ThreePlayerZeroSumCode where
  /-- Player 1's rational payoff tensor `A[i][j][k]`. -/
  matA : List (List (List ℚ))
  /-- Player 2's rational payoff tensor `B[i][j][k]`. -/
  matB : List (List (List ℚ))
  /-- Player 3's rational payoff tensor `C[i][j][k]`. -/
  matC : List (List (List ℚ))
deriving DecidableEq, Repr

/-- Binary encoding of three-player rational games as `(matA, matB, matC)` via `encRatTensor`. -/
enc_structure encThreePlayerZeroSum : ThreePlayerZeroSumCode where
  matA : encRatTensor,
  matB : encRatTensor,
  matC : encRatTensor

namespace ThreePlayerZeroSumCode

/-- Number of pure strategies of player 1. -/
@[expose] def rows (c : ThreePlayerZeroSumCode) : ℕ := c.matA.length

/-- Number of pure strategies of player 2. -/
@[expose] def cols (c : ThreePlayerZeroSumCode) : ℕ := (c.matA.headD []).length

/-- Number of pure strategies of player 3. -/
@[expose] def depth (c : ThreePlayerZeroSumCode) : ℕ := ((c.matA.headD []).headD []).length

/-- Entry `(i, j, k)` of a 3D rational tensor, padded with `0`. -/
@[expose] def entry (M : List (List (List ℚ))) (i j k : ℕ) : ℚ :=
  ((M.getD i []).getD j []).getD k 0

/-- Predicate asserting `c` encodes nonempty rectangular `rows × cols × depth` payoff tensors whose
three players' payoffs sum to `0` at every pure action profile. -/
@[expose] def WellFormed (c : ThreePlayerZeroSumCode) : Prop :=
  0 < c.rows ∧ 0 < c.cols ∧ 0 < c.depth ∧
    c.matB.length = c.rows ∧ c.matC.length = c.rows ∧
    (∀ r ∈ c.matA, r.length = c.cols ∧ ∀ s ∈ r, s.length = c.depth) ∧
    (∀ r ∈ c.matB, r.length = c.cols ∧ ∀ s ∈ r, s.length = c.depth) ∧
    (∀ r ∈ c.matC, r.length = c.cols ∧ ∀ s ∈ r, s.length = c.depth) ∧
    ∀ (i : Fin c.rows) (j : Fin c.cols) (k : Fin c.depth),
      entry c.matA i.val j.val k.val + entry c.matB i.val j.val k.val +
        entry c.matC i.val j.val k.val = 0

/-- Exact rational mixed Nash equilibrium condition for a three-player game code `c`. -/
@[expose] def IsRationalNash (c : ThreePlayerZeroSumCode) (x y z : List ℚ) : Prop :=
  x.length = c.rows ∧ y.length = c.cols ∧ z.length = c.depth ∧
    (∀ q ∈ x, 0 ≤ q) ∧ x.sum = 1 ∧
    (∀ q ∈ y, 0 ≤ q) ∧ y.sum = 1 ∧
    (∀ q ∈ z, 0 ≤ q) ∧ z.sum = 1 ∧
    (∀ i : Fin c.rows,
      (∑ j : Fin c.cols, ∑ k : Fin c.depth,
          entry c.matA i.val j.val k.val * y.getD j.val 0 * z.getD k.val 0) ≤
        ∑ a : Fin c.rows, ∑ j : Fin c.cols, ∑ k : Fin c.depth,
          x.getD a.val 0 * entry c.matA a.val j.val k.val * y.getD j.val 0 * z.getD k.val 0) ∧
    (∀ j : Fin c.cols,
      (∑ i : Fin c.rows, ∑ k : Fin c.depth,
          x.getD i.val 0 * entry c.matB i.val j.val k.val * z.getD k.val 0) ≤
        ∑ i : Fin c.rows, ∑ b : Fin c.cols, ∑ k : Fin c.depth,
          x.getD i.val 0 * entry c.matB i.val b.val k.val * y.getD b.val 0 * z.getD k.val 0) ∧
    (∀ k : Fin c.depth,
      (∑ i : Fin c.rows, ∑ j : Fin c.cols,
          x.getD i.val 0 * y.getD j.val 0 * entry c.matC i.val j.val k.val) ≤
        ∑ i : Fin c.rows, ∑ j : Fin c.cols, ∑ d : Fin c.depth,
          x.getD i.val 0 * y.getD j.val 0 * entry c.matC i.val j.val d.val * z.getD d.val 0)

/-- The exact rational Nash equilibrium search problem on three-player zero-sum game codes (with
empty witness `[]` on malformed codes). -/
@[expose] def RationalNashSearch (c : ThreePlayerZeroSumCode) (w : List Bool) : Prop :=
  (c.WellFormed ∧
    ∃ t : ThreePlayerStrategyTriple,
      w = encThreePlayerWitness t ∧ c.IsRationalNash t.pair.x t.pair.y t.z) ∨
  (¬ c.WellFormed ∧ w = [])

end ThreePlayerZeroSumCode

namespace BimatrixCode

/-- Exact rational Nash equilibrium search problem on `BimatrixCode` (without an artificial bit
length cap; total because `BimatrixNash` is total). -/
@[expose] def RationalNashSearch (c : BimatrixCode) (w : List Bool) : Prop :=
  if c.wellFormedB then
    ∃ s : StrategyPair, w = encWitness s ∧ c.IsRationalNash s.x s.y
  else w = []

/-- Every `BimatrixCode` admits a rational Nash witness. -/
theorem rationalNashSearch_isTotalSearch : IsTotalSearch RationalNashSearch := fun c => by
  obtain ⟨w, hw⟩ := BimatrixNash_isTotalSearch c
  refine ⟨w, ?_⟩
  unfold RationalNashSearch
  unfold BimatrixNash at hw
  split_ifs at hw ⊢
  · exact hw.2
  · exact hw

private def wrapMat (M : List (List ℚ)) : List (List (List ℚ)) :=
  M.map fun row => row.map fun q => [q]

private def negSumRow (r₁ r₂ : List ℚ) : List (List ℚ) :=
  (r₁.zip r₂).map fun pq => [-(pq.1 + pq.2)]

private def negSumMat (A B : List (List ℚ)) : List (List (List ℚ)) :=
  (A.zip B).map fun rows => negSumRow rows.1 rows.2

/-- Polynomial-time reduction mapping a two-player `BimatrixCode` `(A, B)` to an `m × n × 1`
three-player zero-sum game code `(A', B', -(A' + B'))` ([TardosVazirani2007], Exercise 1.3, p. 26).
Malformed bimatrix codes map to the malformed empty code `⟨[], [], []⟩`. -/
def toThreePlayerZeroSumCode (c : BimatrixCode) : ThreePlayerZeroSumCode :=
  if c.wellFormedB then
    ⟨wrapMat c.matA, wrapMat c.matB, negSumMat c.matA c.matB⟩
  else
    ⟨[], [], []⟩

private theorem wrapMat_polytime :
    ComputableInPolyTime wrapMat (encList (encList encRat)) encRatTensor := by
  have hsingle : ComputableInPolyTime (fun q : ℚ => [q]) encRat (encList encRat) := by
    fun_prop
  have hrow : ComputableInPolyTime (fun row : List ℚ => row.map fun q => [q])
      (encList encRat) (encList (encList encRat)) :=
    ComputableInPolyTime.map hsingle
  exact ComputableInPolyTime.map hrow

private theorem negSumMat_polytime :
    ComputableInPolyTime (fun p : List (List ℚ) × List (List ℚ) => negSumMat p.1 p.2)
      (encPair (encList (encList encRat)) (encList (encList encRat))) encRatTensor := by
  have hcell : ComputableInPolyTime (fun pq : ℚ × ℚ => [-(pq.1 + pq.2)])
      (encPair encRat encRat) (encList encRat) := by
    fun_prop
  have hrow : ComputableInPolyTime (fun p : List ℚ × List ℚ => negSumRow p.1 p.2)
      (encPair (encList encRat) (encList encRat)) (encList (encList encRat)) :=
    (ComputableInPolyTime.map hcell).comp (ComputableInPolyTime.zip encRat encRat)
  exact (ComputableInPolyTime.map hrow).comp
    (ComputableInPolyTime.zip (encList encRat) (encList encRat))

@[fun_prop]
theorem toThreePlayerZeroSumCode_polytime :
    ComputableInPolyTime toThreePlayerZeroSumCode encBimatrix encThreePlayerZeroSum := by
  unfold toThreePlayerZeroSumCode
  have hA : ComputableInPolyTime (fun c : BimatrixCode => wrapMat c.matA)
      encBimatrix encRatTensor := wrapMat_polytime.comp (by fun_prop)
  have hB : ComputableInPolyTime (fun c : BimatrixCode => wrapMat c.matB)
      encBimatrix encRatTensor := wrapMat_polytime.comp (by fun_prop)
  have hAB : ComputableInPolyTime (fun c : BimatrixCode => (c.matA, c.matB))
      encBimatrix (encPair (encList (encList encRat)) (encList (encList encRat))) := by fun_prop
  have hC : ComputableInPolyTime (fun c : BimatrixCode => negSumMat c.matA c.matB)
      encBimatrix encRatTensor := negSumMat_polytime.comp hAB
  fun_prop

private theorem getD_wrapMat (M : List (List ℚ)) (i j : ℕ) :
    ThreePlayerZeroSumCode.entry (wrapMat M) i j 0 = (M.getD i []).getD j 0 := by
  simp only [ThreePlayerZeroSumCode.entry, wrapMat, List.getD_eq_getElem?_getD]
  rw [List.getElem?_map]
  cases hMi : M[i]? with
  | none => simp
  | some row =>
    simp only [Option.map_some, Option.getD_some, List.getElem?_map]
    cases hrij : row[j]? with
    | none => simp
    | some q => simp

private theorem getD_negSumMat {A B : List (List ℚ)} {rows cols : ℕ}
    (hA : A.length = rows) (hB : B.length = rows)
    (hAr : ∀ r ∈ A, r.length = cols) (hBr : ∀ r ∈ B, r.length = cols)
    {i j : ℕ} (hi : i < rows) (hj : j < cols) :
    ThreePlayerZeroSumCode.entry (negSumMat A B) i j 0 =
      -((A.getD i []).getD j 0 + (B.getD i []).getD j 0) := by
  simp only [ThreePlayerZeroSumCode.entry, negSumMat, negSumRow, List.getD_eq_getElem?_getD]
  have hiA : i < A.length := hA.symm ▸ hi
  have hiB : i < B.length := hB.symm ▸ hi
  have hzip_i : (A.zip B)[i]? = some (A[i], B[i]) := by
    rw [List.getElem?_eq_getElem (by simp [hiA, hiB]), List.getElem_zip]
  have hjA : j < A[i].length := (hAr A[i] (List.getElem_mem hiA)).symm ▸ hj
  have hjB : j < B[i].length := (hBr B[i] (List.getElem_mem hiB)).symm ▸ hj
  have hzip_j : (A[i].zip B[i])[j]? = some (A[i][j], B[i][j]) := by
    rw [List.getElem?_eq_getElem (by simp [hjA, hjB]), List.getElem_zip]
  rw [List.getElem?_map, hzip_i]
  simp only [Option.map_some, Option.getD_some, List.getElem?_map, hzip_j]
  simp [List.getElem?_eq_getElem hiA, List.getElem?_eq_getElem hiB,
    List.getElem?_eq_getElem hjA, List.getElem?_eq_getElem hjB]

theorem wellFormed_toThreePlayerZeroSumCode_iff (c : BimatrixCode) :
    c.toThreePlayerZeroSumCode.WellFormed ↔ c.WellFormed := by
  rw [wellFormed_iff_wellFormedB]
  by_cases hwb : c.wellFormedB = true
  · simp only [toThreePlayerZeroSumCode, hwb, ite_true, iff_true]
    have hwf := (wellFormed_iff_wellFormedB c).mpr hwb
    obtain ⟨hrows, hcols, hBlen, hAr, hBr⟩ := hwf
    have hrows_eq : (⟨wrapMat c.matA, wrapMat c.matB, negSumMat c.matA c.matB⟩ :
        ThreePlayerZeroSumCode).rows = c.rows := by
      simp [ThreePlayerZeroSumCode.rows, wrapMat, BimatrixCode.rows]
    have hheadA : c.matA ≠ [] := List.ne_nil_of_length_pos hrows
    obtain ⟨r0, rs, hr0⟩ := List.exists_cons_of_ne_nil hheadA
    have hr0_len : r0.length = c.cols := hAr r0 (by simp [hr0])
    have hr0_ne : r0 ≠ [] := List.ne_nil_of_length_pos (hr0_len.symm ▸ hcols)
    obtain ⟨q0, qs, hq0⟩ := List.exists_cons_of_ne_nil hr0_ne
    have hcols_eq : (⟨wrapMat c.matA, wrapMat c.matB, negSumMat c.matA c.matB⟩ :
        ThreePlayerZeroSumCode).cols = c.cols := by
      simp [ThreePlayerZeroSumCode.cols, wrapMat, hr0, hr0_len]
    have hdepth_eq : (⟨wrapMat c.matA, wrapMat c.matB, negSumMat c.matA c.matB⟩ :
        ThreePlayerZeroSumCode).depth = 1 := by
      simp [ThreePlayerZeroSumCode.depth, wrapMat, hr0, hq0]
    refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hrows_eq]; simp [wrapMat, hBlen]
    · rw [hrows_eq]; simp [negSumMat, BimatrixCode.rows, hBlen]
    · intro r hr
      simp only [wrapMat, List.mem_map] at hr
      obtain ⟨row, hrow, rfl⟩ := hr
      refine ⟨by simp [hcols_eq, hAr row hrow], fun s hs => ?_⟩
      simp only [List.mem_map] at hs
      obtain ⟨q, _, rfl⟩ := hs
      simp [hdepth_eq]
    · intro r hr
      simp only [wrapMat, List.mem_map] at hr
      obtain ⟨row, hrow, rfl⟩ := hr
      refine ⟨by simp [hcols_eq, hBr row hrow], fun s hs => ?_⟩
      simp only [List.mem_map] at hs
      obtain ⟨q, _, rfl⟩ := hs
      simp [hdepth_eq]
    · intro r hr
      simp only [negSumMat, List.mem_map] at hr
      obtain ⟨⟨r₁, r₂⟩, hmem, rfl⟩ := hr
      have hr₁ := List.of_mem_zip hmem |>.1
      have hr₂ := List.of_mem_zip hmem |>.2
      refine ⟨by simp [negSumRow, hcols_eq, hAr r₁ hr₁, hBr r₂ hr₂], fun s hs => ?_⟩
      simp only [negSumRow, List.mem_map] at hs
      obtain ⟨pq, _, rfl⟩ := hs
      simp [hdepth_eq]
    · intro i j k
      have hk0 : k.val = 0 := by omega
      rw [hk0, getD_wrapMat, getD_wrapMat,
        getD_negSumMat (rows := c.rows) (cols := c.cols) rfl hBlen hAr hBr
          (by omega) (by omega)]
      ring
  · simp only [toThreePlayerZeroSumCode, hwb, Bool.false_eq_true, ite_false, iff_false]
    intro h
    have := h.1
    simp [ThreePlayerZeroSumCode.rows] at this

/-- Equivalence between rational Nash equilibria of `c` and rational Nash equilibria of
`c.toThreePlayerZeroSumCode`. -/
theorem isRationalNash_toThreePlayerZeroSumCode_iff {c : BimatrixCode} (hwf : c.WellFormed)
    (x y z : List ℚ) :
    c.toThreePlayerZeroSumCode.IsRationalNash x y z ↔ c.IsRationalNash x y ∧ z = [1] := by
  have hwb : c.wellFormedB = true := (wellFormed_iff_wellFormedB c).mp hwf
  obtain ⟨hrows, hcols, hBlen, hAr, hBr⟩ := hwf
  have hheadA : c.matA ≠ [] := List.ne_nil_of_length_pos hrows
  obtain ⟨r0, rs, hr0⟩ := List.exists_cons_of_ne_nil hheadA
  have hr0_len : r0.length = c.cols := hAr r0 (by simp [hr0])
  have hr0_ne : r0 ≠ [] := List.ne_nil_of_length_pos (hr0_len.symm ▸ hcols)
  obtain ⟨q0, qs, hq0⟩ := List.exists_cons_of_ne_nil hr0_ne
  have hrows_eq : c.toThreePlayerZeroSumCode.rows = c.rows := by
    simp [toThreePlayerZeroSumCode, hwb, ThreePlayerZeroSumCode.rows, wrapMat, BimatrixCode.rows]
  have hcols_eq : c.toThreePlayerZeroSumCode.cols = c.cols := by
    simp [toThreePlayerZeroSumCode, hwb, ThreePlayerZeroSumCode.cols, wrapMat, hr0, hr0_len]
  have hdepth_eq : c.toThreePlayerZeroSumCode.depth = 1 := by
    simp [toThreePlayerZeroSumCode, hwb, ThreePlayerZeroSumCode.depth, wrapMat, hr0, hq0]
  have hA_nat : ∀ (i j : ℕ),
      ThreePlayerZeroSumCode.entry c.toThreePlayerZeroSumCode.matA i j 0 =
        (c.matA.getD i []).getD j 0 := fun i j => by
    simp only [toThreePlayerZeroSumCode, hwb, ite_true, getD_wrapMat]
  have hB_nat : ∀ (i j : ℕ),
      ThreePlayerZeroSumCode.entry c.toThreePlayerZeroSumCode.matB i j 0 =
        (c.matB.getD i []).getD j 0 := fun i j => by
    simp only [toThreePlayerZeroSumCode, hwb, ite_true, getD_wrapMat]
  have hfin1 : ∀ (f : Fin c.toThreePlayerZeroSumCode.depth → ℚ),
      ∑ k : Fin c.toThreePlayerZeroSumCode.depth, f k = f ⟨0, by omega⟩ := fun f => by
    refine Finset.sum_eq_single (⟨0, by omega⟩ : Fin c.toThreePlayerZeroSumCode.depth)
      (fun k _ hk => absurd (Fin.ext (by omega : k.val = 0)) hk)
      (fun h => absurd (Finset.mem_univ _) h)
  have hsumA_row : ∀ (i : Fin c.rows),
      (∑ j : Fin c.toThreePlayerZeroSumCode.cols,
          (c.matA.getD i.val []).getD j.val 0 * y.getD j.val 0) =
        ∑ j : Fin c.cols, c.toMatA i j * y.getD j.val 0 := fun i =>
    Fintype.sum_equiv (finCongr hcols_eq) _ _ fun _ => rfl
  have hsumA_tot :
      (∑ a : Fin c.toThreePlayerZeroSumCode.rows,
          ∑ j : Fin c.toThreePlayerZeroSumCode.cols,
            x.getD a.val 0 * (c.matA.getD a.val []).getD j.val 0 * y.getD j.val 0) =
        ∑ a : Fin c.rows, ∑ j : Fin c.cols, x.getD a.val 0 * c.toMatA a j * y.getD j.val 0 :=
    Fintype.sum_equiv (finCongr hrows_eq) _ _ fun _ =>
      Fintype.sum_equiv (finCongr hcols_eq) _ _ fun _ => rfl
  have hsumB_col : ∀ (j : Fin c.cols),
      (∑ i : Fin c.toThreePlayerZeroSumCode.rows,
          x.getD i.val 0 * (c.matB.getD i.val []).getD j.val 0) =
        ∑ i : Fin c.rows, x.getD i.val 0 * c.toMatB i j := fun j =>
    Fintype.sum_equiv (finCongr hrows_eq) _ _ fun _ => rfl
  have hsumB_tot :
      (∑ i : Fin c.toThreePlayerZeroSumCode.rows,
          ∑ b : Fin c.toThreePlayerZeroSumCode.cols,
            x.getD i.val 0 * (c.matB.getD i.val []).getD b.val 0 * y.getD b.val 0) =
        ∑ i : Fin c.rows, ∑ b : Fin c.cols, x.getD i.val 0 * c.toMatB i b * y.getD b.val 0 :=
    Fintype.sum_equiv (finCongr hrows_eq) _ _ fun _ =>
      Fintype.sum_equiv (finCongr hcols_eq) _ _ fun _ => rfl
  constructor
  · rintro ⟨hxlen, hylen, hzlen, hxnn, hxsum, hynn, hysum, hznn, hzsum, hbr1, hbr2, _⟩
    have hz1 : z = [1] := by
      have hzlen1 : z.length = 1 := hzlen.trans hdepth_eq
      match z, hzlen1, hzsum with
      | [a], _, hsum =>
        simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
        rw [hsum]
    refine ⟨⟨hxlen.trans hrows_eq, hylen.trans hcols_eq, hxnn, hxsum, hynn, hysum, ?_, ?_⟩, hz1⟩
    · intro i
      have h := hbr1 ⟨i.val, hrows_eq.symm ▸ i.isLt⟩
      simp_rw [hfin1, hA_nat, hz1, List.getD_cons_zero, mul_one] at h
      rwa [hsumA_row i, hsumA_tot] at h
    · intro j
      have h := hbr2 ⟨j.val, hcols_eq.symm ▸ j.isLt⟩
      simp_rw [hfin1, hB_nat, hz1, List.getD_cons_zero, mul_one] at h
      rwa [hsumB_col j, hsumB_tot] at h
  · rintro ⟨⟨hxlen, hylen, hxnn, hxsum, hynn, hysum, hbr1, hbr2⟩, rfl⟩
    refine ⟨hxlen.trans hrows_eq.symm, hylen.trans hcols_eq.symm, by simp [hdepth_eq],
      hxnn, hxsum, hynn, hysum, by simp, by simp, ?_, ?_, ?_⟩
    · intro i
      simp_rw [hfin1, hA_nat, List.getD_cons_zero, mul_one]
      rw [hsumA_row ⟨i.val, hrows_eq ▸ i.isLt⟩, hsumA_tot]
      exact hbr1 ⟨i.val, hrows_eq ▸ i.isLt⟩
    · intro j
      simp_rw [hfin1, hB_nat, List.getD_cons_zero, mul_one]
      rw [hsumB_col ⟨j.val, hcols_eq ▸ j.isLt⟩, hsumB_tot]
      exact hbr2 ⟨j.val, hcols_eq ▸ j.isLt⟩
    · intro k
      have hk0 : k.val = 0 := by omega
      simp_rw [hfin1, List.getD_cons_zero, mul_one, hk0]
      exact le_rfl

end BimatrixCode

private def extractBimatrixWitness (p : BimatrixCode × List Bool) : List Bool :=
  if p.1.wellFormedB then ((Decoder.pair Decoder.bits Decoder.bits).decode p.2).1 else []

private theorem extractBimatrixWitness_polytime :
    ComputableInPolyTime extractBimatrixWitness (encPair encBimatrix encBits) encBits := by
  unfold extractBimatrixWitness
  have hdec : ComputableInPolyTime (Decoder.pair Decoder.bits Decoder.bits).decode
      encBits (encPair encBits encBits) :=
    (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
  fun_prop

/-- **NRTV Exercise 1.3 (polynomial-time search reduction)** ([TardosVazirani2007], Exercise 1.3,
p. 26): finding an exact rational Nash equilibrium in a general two-player bimatrix game reduces
in polynomial time (on multi-tape Turing machines) to finding a rational Nash equilibrium in a
three-player zero-sum game. -/
theorem searchReducible_bimatrixRationalNash_threePlayerZeroSum :
    SearchReducible encBimatrix encThreePlayerZeroSum
      BimatrixCode.RationalNashSearch ThreePlayerZeroSumCode.RationalNashSearch := by
  refine ⟨BimatrixCode.toThreePlayerZeroSumCode, extractBimatrixWitness,
    BimatrixCode.toThreePlayerZeroSumCode_polytime, extractBimatrixWitness_polytime, ?_, ?_⟩
  · intro c ⟨w, hw⟩
    by_cases hwb : c.wellFormedB = true
    · have hwf : c.WellFormed := (BimatrixCode.wellFormed_iff_wellFormedB c).mpr hwb
      simp only [BimatrixCode.RationalNashSearch, hwb, ite_true] at hw
      obtain ⟨s, rfl, hs⟩ := hw
      refine ⟨encThreePlayerWitness ⟨s, [1]⟩, Or.inl ⟨?_, ⟨s, [1]⟩, rfl, ?_⟩⟩
      · exact (BimatrixCode.wellFormed_toThreePlayerZeroSumCode_iff c).2 hwf
      · exact (BimatrixCode.isRationalNash_toThreePlayerZeroSumCode_iff hwf s.x s.y [1]).2 ⟨hs, rfl⟩
    · have hnw : ¬ c.WellFormed := fun h => hwb ((BimatrixCode.wellFormed_iff_wellFormedB c).mp h)
      refine ⟨[], Or.inr ⟨?_, rfl⟩⟩
      rwa [BimatrixCode.wellFormed_toThreePlayerZeroSumCode_iff]
  · intro c w hw
    by_cases hwb : c.wellFormedB = true
    · have hwf : c.WellFormed := (BimatrixCode.wellFormed_iff_wellFormedB c).mpr hwb
      have hwf3 : c.toThreePlayerZeroSumCode.WellFormed :=
        (BimatrixCode.wellFormed_toThreePlayerZeroSumCode_iff c).2 hwf
      rcases hw with ⟨_, t, rfl, ht⟩ | ⟨hnwf3, _⟩
      · have hpair : c.IsRationalNash t.pair.x t.pair.y :=
          ((BimatrixCode.isRationalNash_toThreePlayerZeroSumCode_iff hwf _ _ _).1 ht).1
        have hdec_eq : extractBimatrixWitness (c, encThreePlayerWitness t) = encWitness t.pair := by
          simp only [extractBimatrixWitness, hwb, ite_true]
          have henc : encThreePlayerWitness t =
              encPair encBits encBits (encWitness t.pair, encList encRat t.z) := by
            simp [encThreePlayerWitness_apply, encPair_apply]
          rw [henc, (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
        simp only [BimatrixCode.RationalNashSearch, hwb, ite_true, hdec_eq]
        exact ⟨t.pair, rfl, hpair⟩
      · exact absurd hwf3 hnwf3
    · have hnw : ¬ c.WellFormed := fun h => hwb ((BimatrixCode.wellFormed_iff_wellFormedB c).mp h)
      have hnw3 : ¬ c.toThreePlayerZeroSumCode.WellFormed := by
        rwa [BimatrixCode.wellFormed_toThreePlayerZeroSumCode_iff]
      rcases hw with ⟨hwf3, _⟩ | ⟨_, rfl⟩
      · exact absurd hwf3 hnw3
      · simp [BimatrixCode.RationalNashSearch, extractBimatrixWitness, hwb]

end Cslib.GameTheory
