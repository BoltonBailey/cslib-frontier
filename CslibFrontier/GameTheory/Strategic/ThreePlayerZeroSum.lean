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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.GameTheory.Bimatrix.PPAD
import CslibFrontier.Tactic.PolyTime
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
  refine ⟨fun h s => by rw [BimatrixGame.IsZeroSum] at h; simp [CostGame.socialCost, toCostGame, h],
    fun h => Matrix.ext fun i j => ?_⟩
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
  refine ⟨fun h b a => ?_, fun h k a => ?_⟩
  · cases b
    exacts [by simpa [toThreePlayerZeroSum, toCostGame] using h 0 a,
      by simpa [toThreePlayerZeroSum, toCostGame] using h 1 a]
  · fin_cases k
    · simpa [toThreePlayerZeroSum, toCostGame] using h false a
    · simpa [toThreePlayerZeroSum, toCostGame] using h true a
    · rw [Subsingleton.elim a (s 2), Function.update_eq_self]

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
  funext k a
  fin_cases k
  exacts [rfl, rfl, by simpa [threePlayerProfile] using (hp 2).sum_eq_one]

theorem deviationCost_toThreePlayerZeroSum_zero (G : BimatrixGame M N) {x : M → ℝ} (y : N → ℝ)
    (hx : ∑ i, x i = 1) (i : M) :
    G.toThreePlayerZeroSum.deviationCost (threePlayerProfile x y) 0 (ULift.up i) =
      -(G.A *ᵥ y) i := by
  have hp : ∀ k : Fin 3, k ≠ 1 → ∑ a, threePlayerProfile x y k a = 1 := fun k hk => by
    fin_cases k
    exacts [by rwa [sum_threePlayerStrategy_zero], absurd rfl hk, sum_threePlayerStrategy_two _]
  rw [CostGame.deviationCost_def,
    show (∑ s, productWeight (threePlayerProfile x y) s *
        G.toThreePlayerZeroSum.cost 0 (update s 0 (ULift.up i))) =
      ∑ s, productWeight (threePlayerProfile x y) s *
        (fun c : ThreePlayerStrategy M N 1 => -G.A i c.down) (s 1) from
      sum_congr rfl fun s _ => by
        simp [toThreePlayerZeroSum],
    sum_productWeight_mul_apply hp fun c : ThreePlayerStrategy M N 1 => -G.A i c.down,
    sum_threePlayerStrategy_one]
  simp only [threePlayerProfile_one, mulVec, dotProduct, ← sum_neg_distrib, mul_neg, mul_comm]

theorem deviationCost_toThreePlayerZeroSum_one (G : BimatrixGame M N) (x : M → ℝ) {y : N → ℝ}
    (hy : ∑ j, y j = 1) (j : N) :
    G.toThreePlayerZeroSum.deviationCost (threePlayerProfile x y) 1 (ULift.up j) =
      -(x ᵥ* G.B) j := by
  have hp : ∀ k : Fin 3, k ≠ 0 → ∑ a, threePlayerProfile x y k a = 1 := fun k hk => by
    fin_cases k
    exacts [absurd rfl hk, by rwa [sum_threePlayerStrategy_one], sum_threePlayerStrategy_two _]
  rw [CostGame.deviationCost_def,
    show (∑ s, productWeight (threePlayerProfile x y) s *
        G.toThreePlayerZeroSum.cost 1 (update s 1 (ULift.up j))) =
      ∑ s, productWeight (threePlayerProfile x y) s *
        (fun c : ThreePlayerStrategy M N 0 => -G.B c.down j) (s 0) from
      sum_congr rfl fun s _ => by
        simp [toThreePlayerZeroSum],
    sum_productWeight_mul_apply hp fun c : ThreePlayerStrategy M N 0 => -G.B c.down j,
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
  exact sum_congr rfl fun s _ => by rw [Subsingleton.elim u (s 2), update_eq_self]

/-- `ε`-approximate Nash equilibria (`ε ≥ 0`) also correspond identically between `G` and
`G.toThreePlayerZeroSum`. -/
theorem isApproxNash_iff_isApproxMixedNash_toThreePlayerZeroSum {G : BimatrixGame M N}
    {ε : ℝ} (hε : 0 ≤ ε) {x : M → ℝ} {y : N → ℝ} :
    G.IsApproxNash ε x y ↔
      G.toThreePlayerZeroSum.IsApproxMixedNash ε (threePlayerProfile x y) := by
  rw [isApproxNash_iff_pure, CostGame.IsApproxMixedNash]
  constructor
  · rintro ⟨⟨hx, h₁⟩, ⟨hy, h₂⟩⟩
    refine ⟨fun k => ?_, fun k a => ?_⟩
    · fin_cases k
      exacts [isMixedStrategy_threePlayerProfile_zero_iff.2 hx,
        isMixedStrategy_threePlayerProfile_one_iff.2 hy,
        isMixedStrategy_threePlayerProfile_two x y]
    · match k, a with
      | 0, ⟨i⟩ =>
        rw [expectedCost_toThreePlayerZeroSum_zero G y hx.sum_eq_one,
          deviationCost_toThreePlayerZeroSum_zero G y hx.sum_eq_one]
        linarith [h₁ i]
      | 1, ⟨j⟩ =>
        rw [expectedCost_toThreePlayerZeroSum_one G x hy.sum_eq_one,
          deviationCost_toThreePlayerZeroSum_one G x hy.sum_eq_one]
        linarith [h₂ j]
      | 2, _ =>
        rw [deviationCost_toThreePlayerZeroSum_two_eq_expectedCost]
        linarith
  · rintro ⟨hmix, hbr⟩
    have hx := isMixedStrategy_threePlayerProfile_zero_iff.1 (hmix 0)
    have hy := isMixedStrategy_threePlayerProfile_one_iff.1 (hmix 1)
    refine ⟨⟨hx, fun i => ?_⟩, ⟨hy, fun j => ?_⟩⟩
    · have h := hbr 0 (ULift.up i)
      rw [expectedCost_toThreePlayerZeroSum_zero G y hx.sum_eq_one,
        deviationCost_toThreePlayerZeroSum_zero G y hx.sum_eq_one] at h
      linarith
    · have h := hbr 1 (ULift.up j)
      rw [expectedCost_toThreePlayerZeroSum_one G x hy.sum_eq_one,
        deviationCost_toThreePlayerZeroSum_one G x hy.sum_eq_one] at h
      linarith

/-- **Exact mixed Nash correspondence for `toThreePlayerZeroSum`** ([TardosVazirani2007],
Exercise 1.3, p. 26): `(x, y)` is a Nash equilibrium of `G` iff `threePlayerProfile x y` is a
mixed Nash equilibrium of the three-player zero-sum game `G.toThreePlayerZeroSum`. -/
theorem isNash_iff_isMixedNash_toThreePlayerZeroSum {G : BimatrixGame M N} {x : M → ℝ}
    {y : N → ℝ} :
    G.IsNash x y ↔ G.toThreePlayerZeroSum.IsMixedNash (threePlayerProfile x y) := by
  rw [← isApproxNash_zero_iff, ← CostGame.isApproxMixedNash_zero_iff]
  exact isApproxNash_iff_isApproxMixedNash_toThreePlayerZeroSum le_rfl

/-- Every mixed Nash equilibrium `p` of `G.toThreePlayerZeroSum` projects directly to a Nash
equilibrium `(x, y)` of `G`. -/
theorem isMixedNash_toThreePlayerZeroSum_iff {G : BimatrixGame M N}
    {p : ∀ k : Fin 3, ThreePlayerStrategy M N k → ℝ} :
    G.toThreePlayerZeroSum.IsMixedNash p ↔
      G.IsNash (fun i => p 0 (ULift.up i)) (fun j => p 1 (ULift.up j)) ∧
        p 2 PUnit.unit = 1 := by
  refine ⟨fun hp => ?_, fun ⟨hG, h2⟩ => ?_⟩
  · have h2 : p 2 PUnit.unit = 1 := by simpa using (hp.1 2).sum_eq_one
    rw [eq_threePlayerProfile_of_isMixedStrategy hp.1] at hp
    exact ⟨isNash_iff_isMixedNash_toThreePlayerZeroSum.2 hp, h2⟩
  · have hp : p = threePlayerProfile (fun i => p 0 (ULift.up i)) (fun j => p 1 (ULift.up j)) := by
      funext k a
      fin_cases k
      exacts [rfl, rfl, h2]
    exact hp ▸ isNash_iff_isMixedNash_toThreePlayerZeroSum.1 hG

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

@[fun_prop]
theorem toThreePlayerZeroSumCode_polytime :
    ComputableInPolyTime toThreePlayerZeroSumCode encBimatrix encThreePlayerZeroSum := by
  polytime [toThreePlayerZeroSumCode, wrapMat, negSumMat, negSumRow]

private theorem getD_wrapMat (M : List (List ℚ)) (i j : ℕ) :
    ThreePlayerZeroSumCode.entry (wrapMat M) i j 0 = (M.getD i []).getD j 0 := by
  simp only [ThreePlayerZeroSumCode.entry, wrapMat, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases M[i]? with
  | none => simp
  | some row =>
    simp only [Option.map_some, Option.getD_some, List.getElem?_map]
    cases row[j]? <;> simp

private theorem getD_negSumMat {A B : List (List ℚ)} {rows cols : ℕ}
    (hA : A.length = rows) (hB : B.length = rows)
    (hAr : ∀ r ∈ A, r.length = cols) (hBr : ∀ r ∈ B, r.length = cols)
    {i j : ℕ} (hi : i < rows) (hj : j < cols) :
    ThreePlayerZeroSumCode.entry (negSumMat A B) i j 0 =
      -((A.getD i []).getD j 0 + (B.getD i []).getD j 0) := by
  have hiA : i < A.length := hA.symm ▸ hi
  have hiB : i < B.length := hB.symm ▸ hi
  have hjA : j < A[i].length := (hAr A[i] (List.getElem_mem hiA)).symm ▸ hj
  have hjB : j < B[i].length := (hBr B[i] (List.getElem_mem hiB)).symm ▸ hj
  simp [ThreePlayerZeroSumCode.entry, negSumMat, negSumRow, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hiA, List.getElem?_eq_getElem hiB,
    List.getElem?_eq_getElem hjA, List.getElem?_eq_getElem hjB,
    List.getElem?_eq_getElem (by simp [hiA, hiB] : i < (A.zip B).length),
    List.getElem?_eq_getElem (by simp [hjA, hjB] : j < (A[i].zip B[i]).length)]

private theorem toThreePlayerZeroSumCode_dims {c : BimatrixCode} (hwf : c.WellFormed) :
    c.toThreePlayerZeroSumCode.rows = c.rows ∧
      c.toThreePlayerZeroSumCode.cols = c.cols ∧
      c.toThreePlayerZeroSumCode.depth = 1 := by
  have hwb : c.wellFormedB = true := (wellFormed_iff_wellFormedB c).mp hwf
  obtain ⟨hrows, hcols, _, hAr, _⟩ := hwf
  obtain ⟨r0, rs, hr0⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hrows)
  have hr0_len : r0.length = c.cols := hAr r0 (by simp [hr0])
  obtain ⟨q0, qs, hq0⟩ := List.exists_cons_of_ne_nil
    (List.ne_nil_of_length_pos (hr0_len.symm ▸ hcols))
  refine ⟨by simp [toThreePlayerZeroSumCode, hwb, ThreePlayerZeroSumCode.rows, wrapMat, rows],
    by simp [toThreePlayerZeroSumCode, hwb, ThreePlayerZeroSumCode.cols, wrapMat, hr0, hr0_len],
    by simp [toThreePlayerZeroSumCode, hwb, ThreePlayerZeroSumCode.depth, wrapMat, hr0, hq0]⟩

theorem wellFormed_toThreePlayerZeroSumCode_iff (c : BimatrixCode) :
    c.toThreePlayerZeroSumCode.WellFormed ↔ c.WellFormed := by
  rw [wellFormed_iff_wellFormedB]
  by_cases hwb : c.wellFormedB = true
  · have hwf := (wellFormed_iff_wellFormedB c).mpr hwb
    obtain ⟨hrows_eq, hcols_eq, hdepth_eq⟩ := toThreePlayerZeroSumCode_dims hwf
    obtain ⟨hrows, hcols, hBlen, hAr, hBr⟩ := hwf
    have hwrap {M : List (List ℚ)} (hM : ∀ r ∈ M, r.length = c.cols) :
        ∀ r ∈ wrapMat M, r.length = c.toThreePlayerZeroSumCode.cols ∧
          ∀ s ∈ r, s.length = c.toThreePlayerZeroSumCode.depth := by
      rintro _ hr
      obtain ⟨row, hrow, rfl⟩ := List.mem_map.1 hr
      refine ⟨by simp [hcols_eq, hM row hrow], fun s hs => ?_⟩
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hs
      simp [hdepth_eq]
    refine iff_of_true ⟨by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩ hwb
    · rw [hrows_eq]
      simp [toThreePlayerZeroSumCode, hwb, wrapMat, hBlen]
    · rw [hrows_eq]
      simp [toThreePlayerZeroSumCode, hwb, negSumMat, rows, hBlen]
    · simpa only [toThreePlayerZeroSumCode, hwb, ite_true] using hwrap hAr
    · simpa only [toThreePlayerZeroSumCode, hwb, ite_true] using hwrap hBr
    · rw [hcols_eq, hdepth_eq]
      simp only [toThreePlayerZeroSumCode, hwb, ite_true]
      rintro _ hr
      obtain ⟨⟨r₁, r₂⟩, hmem, rfl⟩ := List.mem_map.1 hr
      refine ⟨by simp [negSumRow, hAr r₁ (List.of_mem_zip hmem).1,
          hBr r₂ (List.of_mem_zip hmem).2], fun s hs => ?_⟩
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hs
      simp
    · intro i j k
      have hk0 : k.val = 0 := by omega
      simp only [toThreePlayerZeroSumCode, hwb, ite_true, hk0, getD_wrapMat]
      rw [getD_negSumMat (rows := c.rows) (cols := c.cols) rfl hBlen hAr hBr
        (hrows_eq ▸ i.isLt) (hcols_eq ▸ j.isLt)]
      ring
  · refine iff_of_false (fun h => ?_) hwb
    have := h.1
    simp [toThreePlayerZeroSumCode, hwb, ThreePlayerZeroSumCode.rows] at this

/-- Equivalence between rational Nash equilibria of `c` and rational Nash equilibria of
`c.toThreePlayerZeroSumCode`. -/
theorem isRationalNash_toThreePlayerZeroSumCode_iff {c : BimatrixCode} (hwf : c.WellFormed)
    (x y z : List ℚ) :
    c.toThreePlayerZeroSumCode.IsRationalNash x y z ↔ c.IsRationalNash x y ∧ z = [1] := by
  have hwb : c.wellFormedB = true := (wellFormed_iff_wellFormedB c).mp hwf
  obtain ⟨hrows_eq, hcols_eq, hdepth_eq⟩ := toThreePlayerZeroSumCode_dims hwf
  have hA (i j : ℕ) :
      ThreePlayerZeroSumCode.entry c.toThreePlayerZeroSumCode.matA i j 0 =
        (c.matA.getD i []).getD j 0 := by
    simp only [toThreePlayerZeroSumCode, hwb, ite_true, getD_wrapMat]
  have hB (i j : ℕ) :
      ThreePlayerZeroSumCode.entry c.toThreePlayerZeroSumCode.matB i j 0 =
        (c.matB.getD i []).getD j 0 := by
    simp only [toThreePlayerZeroSumCode, hwb, ite_true, getD_wrapMat]
  have hfin1 (f : Fin c.toThreePlayerZeroSumCode.depth → ℚ) :
      ∑ k, f k = f ⟨0, by omega⟩ :=
    Finset.sum_eq_single ⟨0, by omega⟩ (fun k _ hk => (hk (Fin.ext (by omega))).elim) (by simp)
  have hsum_eq {n₁ n₂ : ℕ} (h : n₁ = n₂) {f : Fin n₁ → ℚ} {g : Fin n₂ → ℚ}
      (hfg : ∀ i, f i = g (finCongr h i)) : ∑ i, f i = ∑ j, g j :=
    Fintype.sum_equiv (finCongr h) f g hfg
  have hz_iff : z.length = c.toThreePlayerZeroSumCode.depth ∧ (∀ q ∈ z, 0 ≤ q) ∧ z.sum = 1 ↔
      z = [1] := by
    refine ⟨fun ⟨hl, _, hs⟩ => ?_, by rintro rfl; simp [hdepth_eq]⟩
    match z, hl.trans hdepth_eq, hs with
    | [a], _, hsum => simpa using hsum
  have hbr1_iff :
      (∀ i : Fin c.toThreePlayerZeroSumCode.rows,
        (∑ j : Fin c.toThreePlayerZeroSumCode.cols,
            (c.matA.getD i.val []).getD j.val 0 * y.getD j.val 0) ≤
          ∑ a : Fin c.toThreePlayerZeroSumCode.rows, ∑ j : Fin c.toThreePlayerZeroSumCode.cols,
            x.getD a.val 0 * (c.matA.getD a.val []).getD j.val 0 * y.getD j.val 0) ↔
      (∀ i : Fin c.rows,
        (∑ j : Fin c.cols, c.toMatA i j * y.getD j.val 0) ≤
          ∑ a : Fin c.rows, ∑ j : Fin c.cols, x.getD a.val 0 * c.toMatA a j * y.getD j.val 0) :=
    (finCongr hrows_eq).forall_congr fun i => by
      simp only [toMatA, finCongr_apply, Fin.val_cast]
      exact Eq.to_iff (congrArg₂ (· ≤ ·) (hsum_eq hcols_eq fun _ => rfl)
        (hsum_eq hrows_eq fun _ => hsum_eq hcols_eq fun _ => rfl))
  have hbr2_iff :
      (∀ j : Fin c.toThreePlayerZeroSumCode.cols,
        (∑ i : Fin c.toThreePlayerZeroSumCode.rows,
            x.getD i.val 0 * (c.matB.getD i.val []).getD j.val 0) ≤
          ∑ i : Fin c.toThreePlayerZeroSumCode.rows, ∑ b : Fin c.toThreePlayerZeroSumCode.cols,
            x.getD i.val 0 * (c.matB.getD i.val []).getD b.val 0 * y.getD b.val 0) ↔
      (∀ j : Fin c.cols,
        (∑ i : Fin c.rows, x.getD i.val 0 * c.toMatB i j) ≤
          ∑ i : Fin c.rows, ∑ b : Fin c.cols, x.getD i.val 0 * c.toMatB i b * y.getD b.val 0) :=
    (finCongr hcols_eq).forall_congr fun j => by
      simp only [toMatB, finCongr_apply, Fin.val_cast]
      exact Eq.to_iff (congrArg₂ (· ≤ ·) (hsum_eq hrows_eq fun _ => rfl)
        (hsum_eq hrows_eq fun _ => hsum_eq hcols_eq fun _ => rfl))
  constructor
  · rintro ⟨hxl, hyl, hzl, hxnn, hxs, hynn, hys, hznn, hzs, hbr1, hbr2, _⟩
    obtain rfl : z = [1] := hz_iff.1 ⟨hzl, hznn, hzs⟩
    simp_rw [hfin1, hA, hB, List.getD_cons_zero, mul_one] at hbr1 hbr2
    exact ⟨⟨hxl.trans hrows_eq, hyl.trans hcols_eq, hxnn, hxs, hynn, hys,
      hbr1_iff.1 hbr1, hbr2_iff.1 hbr2⟩, rfl⟩
  · rintro ⟨⟨hxl, hyl, hxnn, hxs, hynn, hys, hbr1, hbr2⟩, rfl⟩
    obtain ⟨hzl, hznn, hzs⟩ := hz_iff.2 rfl
    refine ⟨hxl.trans hrows_eq.symm, hyl.trans hcols_eq.symm, hzl, hxnn, hxs, hynn, hys, hznn, hzs,
      ?_, ?_, fun k => ?_⟩
    · simpa only [hfin1, hA, List.getD_cons_zero, mul_one] using hbr1_iff.2 hbr1
    · simpa only [hfin1, hB, List.getD_cons_zero, mul_one] using hbr2_iff.2 hbr2
    · simp_rw [hfin1, List.getD_cons_zero, mul_one, show k.val = 0 by omega]
      exact le_rfl

end BimatrixCode

private def extractBimatrixWitness (p : BimatrixCode × List Bool) : List Bool :=
  if p.1.wellFormedB then ((Decoder.pair Decoder.bits Decoder.bits).decode p.2).1 else []

private theorem extractBimatrixWitness_polytime :
    ComputableInPolyTime extractBimatrixWitness (encProd encBimatrix encBits) encBits := by
  unfold extractBimatrixWitness
  have hdec := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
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
    · have hwf := (BimatrixCode.wellFormed_iff_wellFormedB c).mpr hwb
      simp only [BimatrixCode.RationalNashSearch, hwb, ite_true] at hw
      obtain ⟨s, rfl, hs⟩ := hw
      exact ⟨encThreePlayerWitness ⟨s, [1]⟩, Or.inl ⟨
        (BimatrixCode.wellFormed_toThreePlayerZeroSumCode_iff c).2 hwf, ⟨s, [1]⟩, rfl,
        (BimatrixCode.isRationalNash_toThreePlayerZeroSumCode_iff hwf s.x s.y [1]).2 ⟨hs, rfl⟩⟩⟩
    · exact ⟨[], Or.inr ⟨fun h => hwb ((BimatrixCode.wellFormed_iff_wellFormedB c).mp
        ((BimatrixCode.wellFormed_toThreePlayerZeroSumCode_iff c).1 h)), rfl⟩⟩
  · intro c w hw
    by_cases hwb : c.wellFormedB = true
    · have hwf := (BimatrixCode.wellFormed_iff_wellFormedB c).mpr hwb
      have hwf3 := (BimatrixCode.wellFormed_toThreePlayerZeroSumCode_iff c).2 hwf
      rcases hw with ⟨_, t, rfl, ht⟩ | ⟨hnwf3, _⟩
      · have hdec : extractBimatrixWitness (c, encThreePlayerWitness t) = encWitness t.pair := by
          simp only [extractBimatrixWitness, hwb, ite_true,
            show encThreePlayerWitness t =
              encProd encBits encBits (encWitness t.pair, encList encRat t.z) by
              simp [encThreePlayerWitness_apply, encProd_apply],
            (Decoder.pair Decoder.bits Decoder.bits).decode_enc]
        simpa only [BimatrixCode.RationalNashSearch, hwb, ite_true, hdec] using
          ⟨t.pair, rfl,
            ((BimatrixCode.isRationalNash_toThreePlayerZeroSumCode_iff hwf _ _ _).1 ht).1⟩
      · exact absurd hwf3 hnwf3
    · rcases hw with ⟨hwf3, _⟩ | ⟨_, rfl⟩
      · exact absurd ((BimatrixCode.wellFormed_iff_wellFormedB c).mp
          ((BimatrixCode.wellFormed_toThreePlayerZeroSumCode_iff c).1 hwf3)) hwb
      · simp [BimatrixCode.RationalNashSearch, extractBimatrixWitness, hwb]

end Cslib.GameTheory
