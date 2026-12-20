/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.SetFamily.BeckFiala
import CslibFrontier.Foundations.Combinatorics.SetFamily.Bollobas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Set-family boundary and separation witnesses (Bollobas and Beck-Fiala)

Consolidated tightness, boundary, and separation witnesses for the Bollobas and Beck-Fiala set-
family theorems.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Merged.Bollobas

open Finset Cslib.ForMathlib.Finset Cslib.ForMathlib.Fintype

-- 1. Tight symmetric Bollobás witness (`r = 2`, `s = 2` on `Fin 4`): all `2`-subsets and their
-- complements achieve equality `∑ = 1` over `ℚ` and `ℝ`, and `#s = 6 = (2 + 2).choose 2`.
private def twoSubsets : Finset (Finset (Fin 4)) :=
  Finset.powersetCard 2 Finset.univ

private theorem twoSubsets_disjoint (S : Finset (Fin 4)) :
    Disjoint S (Finset.univ \ S) :=
  disjoint_sdiff_self_right

private theorem twoSubsets_cross :
    ∀ S ∈ twoSubsets, ∀ T ∈ twoSubsets, S ≠ T → ¬ Disjoint S (Finset.univ \ T) := by
  intro S hS T hT hST hdisj
  apply hST
  refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
  · by_contra hxT
    exact Finset.disjoint_left.mp hdisj hx (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxT⟩)
  · rw [(Finset.mem_powersetCard.mp hS).2, (Finset.mem_powersetCard.mp hT).2]

private theorem twoSubsets_card : #twoSubsets = 6 := by
  rw [twoSubsets, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  decide

example :
    ∑ S ∈ twoSubsets, ((#S + #(Finset.univ \ S)).choose #S : ℚ)⁻¹ ≤ 1 :=
  sum_inv_choose_le_one_of_disjoint (fun S _ => twoSubsets_disjoint S) twoSubsets_cross

example :
    ∑ S ∈ twoSubsets, ((#S + #(Finset.univ \ S)).choose #S : ℝ)⁻¹ ≤ 1 :=
  sum_inv_choose_le_one_of_disjoint (fun S _ => twoSubsets_disjoint S) twoSubsets_cross

example :
    ∑ S ∈ twoSubsets, ((#S + #(Finset.univ \ S)).choose #S : ℚ)⁻¹ = 1 ∧
    #twoSubsets ≤ (2 + 2).choose 2 ∧
    #twoSubsets = (2 + 2).choose 2 := by
  refine ⟨?_, card_le_choose_of_disjoint ?_ ?_ (fun S _ => twoSubsets_disjoint S)
      twoSubsets_cross, by rw [twoSubsets_card]; decide⟩
  · have hsum :
        ∑ S ∈ twoSubsets, ((#S + #(Finset.univ \ S)).choose #S : ℚ)⁻¹ =
          ∑ _S ∈ twoSubsets, (6 : ℚ)⁻¹ := by
      refine Finset.sum_congr rfl fun S hS => ?_
      have hcardS : #S = 2 := (Finset.mem_powersetCard.mp hS).2
      have hcardSc : #(Finset.univ \ S) = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
          hcardS]
      rw [hcardS, hcardSc, show Nat.choose 4 2 = 6 by decide]
      norm_num
    rw [hsum, Finset.sum_const, twoSubsets_card]
    norm_num
  · intro S hS
    exact ((Finset.mem_powersetCard.mp hS).2).le
  · intro S hS
    have hcardS : #S = 2 := (Finset.mem_powersetCard.mp hS).2
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
      hcardS]

-- 2. Unequal-size symmetric witness on `Fin 3`: `(A₀, B₀) = ({0}, {1})` of sizes `(1, 1)` and
-- `(A₁, B₁) = ({1, 2}, {0})` of sizes `(2, 1)` give LYM sum `1/2 + 1/3 = 5/6 ≤ 1`.
private def unequalA : Fin 2 → Finset (Fin 3)
  | 0 => {0}
  | 1 => {1, 2}

private def unequalB : Fin 2 → Finset (Fin 3)
  | 0 => {1}
  | 1 => {0}

example :
    ∑ i ∈ (Finset.univ : Finset (Fin 2)),
        ((#(unequalA i) + #(unequalB i)).choose #(unequalA i) : ℚ)⁻¹ ≤ 1 ∧
    ∑ i ∈ (Finset.univ : Finset (Fin 2)),
        ((#(unequalA i) + #(unequalB i)).choose #(unequalA i) : ℚ)⁻¹ = 5 / 6 := by
  refine ⟨sum_inv_choose_le_one_of_disjoint ?_ ?_, ?_⟩
  · intro i _
    fin_cases i <;> decide
  · intro i _ j _ hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  · rw [Fin.sum_univ_two]
    have hcards : #(unequalA 0) = 1 ∧ #(unequalB 0) = 1 ∧
        #(unequalA 1) = 2 ∧ #(unequalB 1) = 1 := by
      refine ⟨by decide, by decide, by decide, by decide⟩
    rw [hcards.1, hcards.2.1, hcards.2.2.1, hcards.2.2.2]
    norm_num

-- 3. Strict separation between Frankl's skew theorem and the symmetric Bollobás theorem:
-- `A = [{0}, {1}]`, `B = [{2}, {0}]` satisfy `i < j → ¬ Disjoint (A i) (B j)` with equality
-- `2 = (1 + 1).choose 1`, whereas the symmetric condition fails at `1 ≠ 0` (`Disjoint {1} {2}`).
private def skewA : Fin 2 → Finset (Fin 3)
  | 0 => {0}
  | 1 => {1}

private def skewB : Fin 2 → Finset (Fin 3)
  | 0 => {2}
  | 1 => {0}

example :
    Fintype.card (Fin 2) ≤ (1 + 1).choose 1 ∧
    Disjoint (skewA 1) (skewB 0) := by
  refine ⟨card_le_choose_of_lt_not_disjoint skewA skewB ?_ ?_ ?_ ?_, by decide⟩
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide

-- 4. Separation showing the LYM sum `≤ 1` fails in the skew setting:
-- `({0}, ∅), (∅, {0})` satisfy Frankl's skew condition (`Fintype.card (Fin 2) ≤ (1 + 1).choose 1`),
-- while `∑ ((#(A i) + #(B i)).choose #(A i))⁻¹ = 2 > 1`.
private def skewLymA : Fin 2 → Finset (Fin 1)
  | 0 => {0}
  | 1 => ∅

private def skewLymB : Fin 2 → Finset (Fin 1)
  | 0 => ∅
  | 1 => {0}

example :
    Fintype.card (Fin 2) ≤ (1 + 1).choose 1 ∧
    (1 : ℚ) < ∑ i ∈ (Finset.univ : Finset (Fin 2)),
        ((#(skewLymA i) + #(skewLymB i)).choose #(skewLymA i) : ℚ)⁻¹ := by
  refine ⟨card_le_choose_of_lt_not_disjoint skewLymA skewLymB ?_ ?_ ?_ ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide
  · rw [Fin.sum_univ_two]
    have hcards : #(skewLymA 0) = 1 ∧ #(skewLymB 0) = 0 ∧
        #(skewLymA 1) = 0 ∧ #(skewLymB 1) = 1 := by
      refine ⟨by decide, by decide, by decide, by decide⟩
    rw [hcards.1, hcards.2.1, hcards.2.2.1, hcards.2.2.2]
    norm_num

-- 5. Boundary case `r = 0, s = 0` and infinite ground type `ℕ`.
example :
    Fintype.card (Fin 1) ≤ (0 + 0).choose 0 :=
  card_le_choose_of_lt_not_disjoint
    (fun _ : Fin 1 => (∅ : Finset ℕ)) (fun _ : Fin 1 => (∅ : Finset ℕ))
    (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => disjoint_empty_left _)
    (fun i j hij => absurd hij (by omega))

end CslibFrontierTests.Merged.Bollobas

namespace CslibFrontierTests.Merged.BeckFiala

open Cslib.Combinatorics Finset

-- Boundary case `t = 0`: every set must be empty and the discrepancy bound `2 * 0 - 1 = 0` holds.
example :
    ∃ χ : Fin 3 → ℤ, (∀ v, χ v = 1 ∨ χ v = -1) ∧
      ∀ i : Fin 2, (∑ v ∈ (fun _ : Fin 2 => (∅ : Finset (Fin 3))) i, χ v).natAbs ≤ 0 :=
  beckFiala (fun _ : Fin 2 => (∅ : Finset (Fin 3))) (t := 0) (fun _ => by simp)

-- Tightness at `t = 1`: a singleton family achieves discrepancy `1 = 2 * 1 - 1` under every
-- coloring.
example :
    (∀ χ : Fin 1 → ℤ, (∀ v, χ v = 1 ∨ χ v = -1) →
      (∑ v ∈ ({0} : Finset (Fin 1)), χ v).natAbs = 1) ∧
    (∃ χ : Fin 1 → ℤ, (∀ v, χ v = 1 ∨ χ v = -1) ∧
      ∀ i : Fin 1, (∑ v ∈ (fun _ : Fin 1 => ({0} : Finset (Fin 1))) i, χ v).natAbs ≤ 1) :=
  ⟨fun χ hχ => by
    rcases hχ 0 with h | h <;> simp [h],
   beckFiala (fun _ : Fin 1 => ({0} : Finset (Fin 1))) (t := 1)
     (fun v => by fin_cases v; decide)⟩

-- Degree-2 triangle family: Beck–Fiala guarantees discrepancy `≤ 3`, while dropping the degree
-- bound to `t = 1` fails cleanly (every ±1 coloring hits `2 > 1`).
private def triSets : Fin 3 → Finset (Fin 3)
  | 0 => {0, 1}
  | 1 => {1, 2}
  | 2 => {2, 0}

example :
    ∃ χ : Fin 3 → ℤ, (∀ v, χ v = 1 ∨ χ v = -1) ∧
      ∀ i : Fin 3, (∑ v ∈ triSets i, χ v).natAbs ≤ 3 :=
  beckFiala triSets (t := 2) (fun v => by fin_cases v <;> decide)

example :
    ¬ ∃ χ : Fin 3 → ℤ, (∀ v, χ v = 1 ∨ χ v = -1) ∧
      ∀ i : Fin 3, (∑ v ∈ triSets i, χ v).natAbs ≤ 1 := by
  rintro ⟨χ, hχ, hbound⟩
  have h0 : (χ 0 + χ 1).natAbs ≤ 1 := by
    simpa [triSets, Finset.sum_insert, Finset.sum_singleton] using hbound 0
  have h1 : (χ 1 + χ 2).natAbs ≤ 1 := by
    simpa [triSets, Finset.sum_insert, Finset.sum_singleton] using hbound 1
  have h2 : (χ 2 + χ 0).natAbs ≤ 1 := by
    simpa [triSets, Finset.sum_insert, Finset.sum_singleton] using hbound 2
  rcases hχ 0 with c0 | c0 <;> rcases hχ 1 with c1 | c1 <;> rcases hχ 2 with c2 | c2 <;>
    simp [c0, c1, c2] at h0 h1 h2

-- Infinite ground type `κ = ℕ` (no `[Fintype κ]` needed) and repeated sets in the family.
example :
    ∃ χ : ℕ → ℤ, (∀ v, χ v = 1 ∨ χ v = -1) ∧
      ∀ i : Fin 2, (∑ v ∈ (fun _ : Fin 2 => ({0, 1, 2} : Finset ℕ)) i, χ v).natAbs ≤ 3 :=
  beckFiala (fun _ : Fin 2 => ({0, 1, 2} : Finset ℕ)) (t := 2)
    (fun _ => (Finset.card_filter_le _ _).trans (by decide))

private def triWeight : Fin 3 → ℚ
  | 0 => 0
  | 1 => 1 / 2
  | 2 => 1

-- Fractional rounding over `ℚ` preserves exact `0`/`1` coordinates and achieves `< t`.
example :
    ∃ χ : Fin 3 → ℤ, (∀ v, χ v = 0 ∨ χ v = 1) ∧ χ 0 = 0 ∧ χ 2 = 1 ∧
      ∀ i : Fin 3, |∑ v ∈ triSets i, ((χ v : ℚ) - triWeight v)| < 2 := by
  obtain ⟨χ, hχ, h0, h1, hb⟩ := beckFiala_rounding triSets (t := 2) (by decide)
    (fun v => by fin_cases v <;> decide) triWeight
    (fun v => by fin_cases v <;> norm_num [triWeight])
    (fun v => by fin_cases v <;> norm_num [triWeight])
  exact ⟨χ, hχ, h0 0 rfl, h1 2 rfl, hb⟩

private noncomputable def triWeightReal : Fin 3 → ℝ
  | 0 => 0
  | 1 => Real.sqrt 2 - 1
  | 2 => 1

-- Fractional rounding over `ℝ` rounds irrational weights while fixing `0`/`1` coordinates.
example :
    ∃ χ : Fin 3 → ℤ, (∀ v, χ v = 0 ∨ χ v = 1) ∧ χ 0 = 0 ∧ χ 2 = 1 ∧
      ∀ i : Fin 3, |∑ v ∈ triSets i, ((χ v : ℝ) - triWeightReal v)| < 2 := by
  have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by simp
  have h2 : Real.sqrt 2 ≤ 2 := by simp
  obtain ⟨χ, hχ, h0, h1', hb⟩ := beckFiala_rounding triSets (t := 2) (by decide)
    (fun v => by fin_cases v <;> decide) triWeightReal
    (fun v => by fin_cases v <;> dsimp only [triWeightReal] <;> linarith)
    (fun v => by fin_cases v <;> dsimp only [triWeightReal] <;> linarith)
  exact ⟨χ, hχ, h0 0 rfl, h1' 2 rfl, hb⟩

-- Generic linearly ordered field usability under `module` encapsulation.
example {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (x : Fin 3 → 𝕜) (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∀ v, x v ≤ 1)
    (h0eq : x 0 = 0) (h2eq : x 2 = 1) :
    ∃ χ : Fin 3 → ℤ, (∀ v, χ v = 0 ∨ χ v = 1) ∧ χ 0 = 0 ∧ χ 2 = 1 ∧
      ∀ i : Fin 3, |∑ v ∈ triSets i, ((χ v : 𝕜) - x v)| < 2 := by
  obtain ⟨χ, hχ, h0, h1, hb⟩ := beckFiala_rounding triSets (t := 2) (by decide)
    (fun v => by fin_cases v <;> decide) x hx0 hx1
  exact ⟨χ, hχ, h0 0 h0eq, h1 2 h2eq, hb⟩

end CslibFrontierTests.Merged.BeckFiala
