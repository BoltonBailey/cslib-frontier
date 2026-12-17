/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.GameTheory.Strategic.Universality.DattaBinary
import CslibFrontier.GameTheory.Strategic.Universality.DattaHorner
import CslibFrontier.GameTheory.Strategic.Universality.DattaThree
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Datta's universality game constructions: boundary and strategy-count checks

Consolidated tests for `DattaBinary`, `DattaThree`, and `DattaHorner`:
* `DattaBinary` on `4 x² - 1 = 0`: 4 players and exact totally mixed Nash equilibrium at `x = 1/2`.
* `DattaThree` on `27 x_j³ - 1 = 0`: sparse table cardinality `7` (vs full box `16`), yielding
  `3, 8, 10` pure strategies and exact equilibrium at `x = (1/3, 1/3)`.
* `DattaHorner` on `27 x_j³ - 1 = 0` (`D = 6`, yielding `3, 5, 7` pure strategies) and the
  degenerate constant-equation boundary `0 = 0` (`D = 0`, `bobNodes = ∅`, `critterWeight = 1/2`
  rather than `1 / (D + 1) = 1`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.Datta

open MvPolynomial Finset Cslib.GameTheory

/-! ### 1. Datta's binary game on `4 x² - 1 = 0` -/

section Binary

open Cslib.GameTheory.DattaBinary

private noncomputable def quad : Fin 1 → MvPolynomial (Fin 1) ℝ :=
  fun _ => monomial (Finsupp.single 0 2) 4 - monomial 0 1

private theorem quad_degree : ∀ j, ∀ e ∈ (quad j).support, ∀ i, e i ≤ 3 := by
  classical
  intro j e he i
  rcases Finset.mem_union.1 (support_sub (Fin 1) _ _ he) with h | h <;>
    rw [Finset.mem_singleton.1 (support_monomial_subset h)] <;> fin_cases i <;> simp

private noncomputable def binRoot : Player 1 3 1 → ℝ
  | .inl _ => 1 / 2
  | .inr (.inl c) => (1 / 2) ^ (c.2.val + 1)
  | .inr (.inr e) => e.elim0

example : Fintype.card (Player 1 3 1) = 4 ∧
    (game (d := 3) quad).IsTotallyMixedNash (binaryProfile binRoot) := by
  refine ⟨by rw [card_player]; rfl, ?_⟩
  rw [isTotallyMixedNash_game_iff quad_degree (by norm_num)]
  refine ⟨fun v => ?_, fun j => ?_, fun c => ?_⟩
  · rcases v with i | c | e
    · norm_num [binRoot]
    · fin_cases c <;> norm_num [binRoot]
    · exact e.elim0
  · norm_num [quad, eval_monomial, binRoot]
  · simp [binRoot]

end Binary

/-! ### 2. Three-player sparse-table and Horner games on `27 x_j³ - 1 = 0` and `0 = 0` -/

private noncomputable def cubes : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  fun j => monomial (Finsupp.single j 3) 27 + monomial 0 (-1)

private theorem mem_support_cubes (j : Fin 2) (s : Fin 2 →₀ ℕ) :
    s ∈ (cubes j).support ↔ s = Finsupp.single j 3 ∨ s = 0 := by
  have hne : Finsupp.single j 3 ≠ 0 := by simp
  by_cases h1 : Finsupp.single j 3 = s
  · subst h1
    simp [cubes, coeff_monomial, MvPolynomial.coeff_one, hne]
  · by_cases h0 : (0 : Fin 2 →₀ ℕ) = s
    · subst h0
      simp [cubes, coeff_monomial, hne.symm]
    · simp [cubes, coeff_monomial, MvPolynomial.coeff_one, Ne.symm h1, Ne.symm h0]

private theorem support_cubes (j : Fin 2) : (cubes j).support = {Finsupp.single j 3, 0} := by
  ext s
  rw [mem_support_cubes, mem_insert, mem_singleton]

private theorem degreeOf_cubes (i j : Fin 2) : degreeOf i (cubes j) = if i = j then 3 else 0 := by
  rw [degreeOf_eq_sup, support_cubes]
  by_cases h : i = j <;> simp [h]

section ThreePlayer

open Cslib.GameTheory.DattaThree

private theorem card_sparseTable_cubes : #(sparseTable cubes) = 7 := by
  have hst : sparseTable cubes = Iic (Finsupp.single 0 3) ∪ Iic (Finsupp.single 1 3) := by
    ext e
    simp only [mem_sparseTable, mem_support_cubes, mem_union, mem_Iic, Fin.exists_fin_two]
    constructor
    · rintro (⟨s, rfl | rfl, h⟩ | ⟨s, rfl | rfl, h⟩)
      · exact .inl h
      · exact .inl (h.trans zero_le)
      · exact .inr h
      · exact .inr (h.trans zero_le)
    · rintro (h | h)
      · exact .inl ⟨_, .inl rfl, h⟩
      · exact .inr ⟨_, .inl rfl, h⟩
  have hinter : Iic (Finsupp.single (0 : Fin 2) 3) ∩ Iic (Finsupp.single 1 3) = {0} := by
    ext e
    simp only [mem_inter, mem_Iic, mem_singleton, Finsupp.le_def, Fin.forall_fin_two]
    constructor
    · rintro ⟨⟨_, h01⟩, h10, _⟩
      ext i
      fin_cases i <;> simp_all
    · rintro rfl
      simp
  have hcard : ∀ j : Fin 2, #(Iic (Finsupp.single j 3)) = 4 := fun j => by
    simp [Finsupp.card_Iic]
  have := card_union_add_card_inter (Iic (Finsupp.single (0 : Fin 2) 3))
    (Iic (Finsupp.single 1 3))
  rw [hinter, hcard, hcard, card_singleton] at this
  rw [hst]
  omega

private noncomputable def threeRoot : Coord (sparseTable cubes) 2 → ℝ
  | ⟨.alice, _⟩ => 1 / 3
  | ⟨.bob, e⟩ => expoPow (fun _ => 1 / 3) (e : sparseTable cubes).val / 8
  | ⟨.critter, _⟩ => 1 / 10

example :
    Fintype.card (Option (Strat (sparseTable cubes) 2 .alice)) = 3 ∧
    Fintype.card (Option (Strat (sparseTable cubes) 2 .bob)) = 8 ∧
    Fintype.card (Option (Strat (sparseTable cubes) 2 .critter)) = 10 ∧
    (game (sparseTable cubes) cubes).IsTotallyMixedNash (simplexProfile threeRoot) := by
  refine ⟨by simp, by simp [card_sparseTable_cubes],
    by simp [card_sparseTable_cubes], ?_⟩
  rw [isTotallyMixedNash_game_iff (isLowerSet_sparseTable cubes)
    (support_subset_sparseTable cubes)]
  refine ⟨⟨fun i => ?_, ?_, fun j => ?_⟩, fun e => ?_, fun e => ?_, fun j _ => ?_, fun j => ?_, ?_⟩
  · norm_num [threeRoot]
  · norm_num [threeRoot]
  · simp [cubes, eval_monomial, threeRoot]; norm_num
  · simp [threeRoot, bobScale, card_sparseTable_cubes]; norm_num
  · norm_num [threeRoot, critterWeight, card_sparseTable_cubes]
  · norm_num [threeRoot, critterWeight, card_sparseTable_cubes]
  · norm_num [threeRoot]
  · simp [threeRoot, card_sparseTable_cubes]; norm_num

end ThreePlayer

section Horner

open Cslib.GameTheory.DattaHorner

-- Horner compression on two cubics: `D = 6` gives `3, 5, 7` pure strategies vs `3, 8, 10` above.
example : chainLength cubes = 6 ∧ Fintype.card (Option (Strat cubes .alice)) = 3 ∧
    Fintype.card (Option (Strat cubes .bob)) = 5 ∧
    Fintype.card (Option (Strat cubes .critter)) = 7 := by
  have hD : chainLength cubes = 6 := by
    simp [chainLength, degreeOf_cubes, Fin.sum_univ_two, Fin.prod_univ_two]
  have := card_strategies (F := cubes) fun j => ⟨j, by simp [degreeOf_cubes]⟩
  rw [hD] at this
  exact ⟨hD, this⟩

-- Degenerate constant-equation boundary `0 = 0`: empty chain (`D = 0`), `critterWeight = 1/2`.
private noncomputable def zeroSys : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ => 0

private theorem bobNodes_zeroSys : bobNodes zeroSys = ∅ := by
  ext ⟨j, p⟩
  simp [mem_bobNodes, mem_nodes, zeroSys]

private noncomputable def solZero : Coord zeroSys → ℝ
  | ⟨.alice, _⟩ => 1 / 3
  | ⟨.bob, _⟩ => 0
  | ⟨.critter, _⟩ => critterWeight zeroSys

example : chainLength zeroSys = 0 ∧ Fintype.card (Option (Strat zeroSys .bob)) = 1 ∧
    Fintype.card (Option (Strat zeroSys .critter)) = 2 ∧ critterWeight zeroSys = 1 / 2 ∧
    (game zeroSys).IsTotallyMixedNash (simplexProfile solZero) := by
  refine ⟨by simp [chainLength, zeroSys], by simp [bobNodes_zeroSys],
    by simp [Fintype.card_sum, bobNodes_zeroSys],
    by norm_num [critterWeight, bobNodes_zeroSys], ?_⟩
  rw [isTotallyMixedNash_game_iff]
  refine ⟨⟨fun i => ?_, ?_, fun j => ?_⟩, fun j p h => ?_, fun _ => rfl, fun _ _ => rfl,
    fun j => ?_, ?_⟩
  · norm_num [solZero]
  · norm_num [solZero]
  · simp [zeroSys]
  · simp [bobNodes_zeroSys] at h
  · norm_num [solZero, critterWeight]; positivity
  · simp [solZero, bobNodes_zeroSys, critterWeight]; norm_num

end Horner

end CslibFrontierTests.GameTheory.Datta
