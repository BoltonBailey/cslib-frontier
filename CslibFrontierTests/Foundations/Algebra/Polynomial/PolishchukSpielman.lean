/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (client tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.PolishchukSpielman
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField

/-!
# Client tests for the Polishchuk–Spielman bivariate low-degree theorem

Strict `module` client using ordinary `import` (no `import all`, no `native_decide`) verifying:
* non-vacuous concrete corrupted-row witness over `ℚ` (`7 × 7` grid, `d₁ = d₂ = 1`, `e₁ = 1`,
  `e₂ = 3`, `#E = 7 < 8`) recovering the unique bivariate polynomial `Q = C X + Y`,
* exact joint-disjointness witness over `ℚ` (`7 × 7` grid, both row `0` and column `0` corrupted
  to `1`, `Q = 0`, `d₁ = d₂ = 0`, `e₁ = e₂ = 1`) achieving exact equality `6 + 6 = 12 = #E` in
  `card_badRows_mul_add_card_badCols_mul_le_card_rowColDisagree` and exercising
  `card_gridDisagree_mul_min_le_card_rowColDisagree`,
* exact characteristic-`2` instantiation over `Cslib.BinaryField 4` (`16 × 16` full grid,
  `d₁ = d₂ = 4`, `e₁ = e₂ = 3`, `#B * (d₁ + e₁) + #A * (d₂ + e₂) = 224 < 256`; concrete
  corrupted-row witness at `d₁ = d₂ = 3`, `e₁ = e₂ = 4`, `#E = 16 < 25`; and concrete
  simultaneously corrupted row+column witness at `d₁ = d₂ = 1`, `e₁ = e₂ = 5`, `#E = 30 < 36`).
-/

public section

open scoped Polynomial.Bivariate

namespace CslibFrontierTests.PolishchukSpielman

open Finset Polynomial Polynomial.Bivariate

/-- Explicit `7`-element grid `{0, 1, 2, 3, 4, 5, 6} ⊆ ℚ`. -/
def ratGrid7 : Finset ℚ := {0, 1, 2, 3, 4, 5, 6}

theorem card_ratGrid7 : #ratGrid7 = 7 := by decide

/-- Target bivariate polynomial `X + Y` over `ℚ` (bidegree `(1, 1)`). -/
noncomputable def targetRatPoly : ℚ[X][Y] := C X + Y

/-- Row oracle for `X + Y` with row `y = 0` corrupted to the constant `99`. -/
noncomputable def corruptedRatRow (y : ℚ) : ℚ[X] :=
  if y = 0 then C 99 else X + C y

/-- Uncorrupted column oracle for `X + Y`. -/
noncomputable def cleanRatCol (x : ℚ) : ℚ[X] :=
  C x + X

/-- Concrete non-vacuous recovery of the unique polynomial `Q = C X + Y` over `ℚ` with row `y = 0`
fully corrupted (`7 × 7` grid, `d₁ = d₂ = 1`, `e₁ = 1`, `e₂ = 3`, `7 * 2 + 7 * 4 = 42 < 49`,
`#E ≤ 7 < 8 = (1 + 1) * (3 + 1)`). -/
example :
    ∃! Q : ℚ[X][Y],
      (swap Q).natDegree ≤ 1 ∧
      Q.natDegree ≤ 1 ∧
      #(ratGrid7.filter fun y => Q.eval (C y) ≠ corruptedRatRow y) ≤ 3 ∧
      #(ratGrid7.filter fun x => Q.map (evalRingHom x) ≠ cleanRatCol x) ≤ 1 ∧
      #(ratGrid7.filter fun y => Q.eval (C y) ≠ corruptedRatRow y) * (#ratGrid7 - 1 - 1) +
          #(ratGrid7.filter fun x => Q.map (evalRingHom x) ≠ cleanRatCol x) * (#ratGrid7 - 1 - 3) ≤
        #(rowColDisagree ratGrid7 ratGrid7 corruptedRatRow cleanRatCol) := by
  refine exists_unique_bivariate_of_rowCol_disagree_lt (d₁ := 1) (d₂ := 1) (e₁ := 1) (e₂ := 3)
    (fun y _ => ?_) (fun x _ => ?_) ?_ ?_
  · dsimp only [corruptedRatRow]
    split_ifs
    · simp
    · exact (natDegree_add_le _ _).trans (by simp)
  · dsimp only [cleanRatCol]
    exact (natDegree_add_le _ _).trans (by simp)
  · rw [card_ratGrid7]; decide
  · have hsub : rowColDisagree ratGrid7 ratGrid7 corruptedRatRow cleanRatCol ⊆
        ratGrid7.image fun x => (x, (0 : ℚ)) := by
      intro ⟨x, y⟩ hp
      rw [rowColDisagree, Finset.mem_filter, Finset.mem_product] at hp
      rcases hp with ⟨⟨hx, _⟩, hne⟩
      by_cases hy : y = 0
      · subst hy; exact Finset.mem_image_of_mem _ hx
      · exfalso; apply hne
        simp [corruptedRatRow, cleanRatCol, hy]
    refine (Finset.card_le_card hsub).trans_lt ?_
    refine (Finset.card_image_le).trans_lt ?_
    rw [card_ratGrid7]; decide

/-- The unique recovered polynomial on `ratGrid7` equals `targetRatPoly = C X + Y`. -/
example (Q : ℚ[X][Y]) (hQX : (swap Q).natDegree ≤ 1)
    (hbadC : #(ratGrid7.filter fun x => Q.map (evalRingHom x) ≠ cleanRatCol x) ≤ 1) :
    Q = targetRatPoly := by
  refine eq_of_card_badCols_le (A := ratGrid7) (d₁ := 1) (e₁ := 1) (col := cleanRatCol)
    hQX ?_ hbadC ?_ (by rw [card_ratGrid7]; decide)
  · have hsw : swap targetRatPoly = Y + C X := by
      simp [targetRatPoly, swap_X, swap_Y]
    rw [hsw]
    exact (natDegree_add_le _ _).trans (by simp)
  · have hempty : (ratGrid7.filter fun x =>
        targetRatPoly.map (evalRingHom x) ≠ cleanRatCol x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _
      simp [targetRatPoly, cleanRatCol]
    rw [hempty]
    simp

/-- Concrete joint-disjointness witness over `ℚ` (`7 × 7` grid, both row `0` and column `0`
corrupted to `1`, `Q = 0`, `d₁ = d₂ = 0`, `e₁ = e₂ = 1`): both `badRows = {0}` and `badCols = {0}`
are nonempty, `#(rowColDisagree) = 12`, and the joint disjointness bound achieves exact equality
`1 * 6 + 1 * 6 = 12 ≤ 12` (alongside the combined union grid bound `13 * (7 * 6) ≤ 7 * 7 * 12`). -/
example :
    let row : ℚ → ℚ[X] := fun y => if y = 0 then 1 else 0
    let col : ℚ → ℚ[X] := fun x => if x = 0 then 1 else 0
    #(ratGrid7.filter fun y => (0 : ℚ[X][Y]).eval (C y) ≠ row y) * (#ratGrid7 - 0 - 1) +
        #(ratGrid7.filter fun x => (0 : ℚ[X][Y]).map (evalRingHom x) ≠ col x) *
          (#ratGrid7 - 0 - 1) ≤
      #(rowColDisagree ratGrid7 ratGrid7 row col) ∧
    #((ratGrid7 ×ˢ ratGrid7).filter fun p =>
        ((0 : ℚ[X][Y]).eval (C p.2)).eval p.1 ≠ (row p.2).eval p.1 ∨
          ((0 : ℚ[X][Y]).map (evalRingHom p.1)).eval p.2 ≠ (col p.1).eval p.2) *
        min (#ratGrid7 * (#ratGrid7 - 0 - 1)) (#ratGrid7 * (#ratGrid7 - 0 - 1)) ≤
      #ratGrid7 * #ratGrid7 * #(rowColDisagree ratGrid7 ratGrid7 row col) ∧
    #(ratGrid7.filter fun y => (0 : ℚ[X][Y]).eval (C y) ≠ row y) = 1 ∧
    #(ratGrid7.filter fun x => (0 : ℚ[X][Y]).map (evalRingHom x) ≠ col x) = 1 ∧
    #(rowColDisagree ratGrid7 ratGrid7 row col) = 12 := by
  intro row col
  have hbadR_eq : (ratGrid7.filter fun y => (0 : ℚ[X][Y]).eval (C y) ≠ row y) = {0} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_singleton, eval_zero, row]
    constructor
    · rintro ⟨_, hne⟩
      by_contra hy
      simp [hy] at hne
    · rintro rfl
      refine ⟨by decide, by simp⟩
  have hbadC_eq : (ratGrid7.filter fun x => (0 : ℚ[X][Y]).map (evalRingHom x) ≠ col x) = {0} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton, Polynomial.map_zero, col]
    constructor
    · rintro ⟨_, hne⟩
      by_contra hx
      simp [hx] at hne
    · rintro rfl
      refine ⟨by decide, by simp⟩
  have hbadR_card : #(ratGrid7.filter fun y => (0 : ℚ[X][Y]).eval (C y) ≠ row y) = 1 := by
    rw [hbadR_eq]; simp
  have hbadC_card : #(ratGrid7.filter fun x => (0 : ℚ[X][Y]).map (evalRingHom x) ≠ col x) = 1 := by
    rw [hbadC_eq]; simp
  have hrow : ∀ y ∈ ratGrid7, (row y).natDegree ≤ 0 := fun y _ => by
    dsimp only [row]; split_ifs <;> simp
  have hcol : ∀ x ∈ ratGrid7, (col x).natDegree ≤ 0 := fun x _ => by
    dsimp only [col]; split_ifs <;> simp
  have hE_eq : rowColDisagree ratGrid7 ratGrid7 row col =
      ((ratGrid7.erase 0).image fun x => (x, (0 : ℚ))) ∪
        ((ratGrid7.erase 0).image fun y => ((0 : ℚ), y)) := by
    ext ⟨x, y⟩
    simp only [rowColDisagree, Finset.mem_filter, Finset.mem_product, Finset.mem_union,
      Finset.mem_image, Finset.mem_erase, Prod.mk.injEq, row, col]
    constructor
    · rintro ⟨⟨hx, hy⟩, hne⟩
      by_cases hx0 : x = 0
      · subst hx0
        by_cases hy0 : y = 0
        · subst hy0; simp at hne
        · exact Or.inr ⟨y, ⟨hy0, hy⟩, rfl, rfl⟩
      · by_cases hy0 : y = 0
        · subst hy0; exact Or.inl ⟨x, ⟨hx0, hx⟩, rfl, rfl⟩
        · simp [hx0, hy0] at hne
    · rintro (⟨x', ⟨hx0, hx⟩, rfl, rfl⟩ | ⟨y', ⟨hy0, hy⟩, rfl, rfl⟩)
      · exact ⟨⟨hx, by decide⟩, by simp [hx0]⟩
      · exact ⟨⟨by decide, hy⟩, by simp [hy0]⟩
  have hE_card : #(rowColDisagree ratGrid7 ratGrid7 row col) = 12 := by
    rw [hE_eq, Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      decide
    · rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_image] at hp1 hp2
      obtain ⟨x, hx, rfl⟩ := hp1
      obtain ⟨y, hy, heq⟩ := hp2
      exact (Finset.mem_erase.mp hx).1 (Prod.mk.inj heq).1.symm
  refine ⟨card_badRows_mul_add_card_badCols_mul_le_card_rowColDisagree
      hrow hcol (by simp) (by simp) hbadR_card.le hbadC_card.le,
    card_gridDisagree_mul_min_le_card_rowColDisagree
      hrow hcol (by simp) (by simp) hbadR_card.le hbadC_card.le,
    hbadR_card, hbadC_card, hE_card⟩

/-- Characteristic-`2` non-vacuous instantiation over `Cslib.BinaryField 4` (`16 × 16` full grid,
`d₁ = d₂ = 4`, `e₁ = e₂ = 3`, `#B * (d₁ + e₁) + #A * (d₂ + e₂) = 224 < 256`, `#E < 16`). -/
example (row col : Cslib.BinaryField 4 → (Cslib.BinaryField 4)[X])
    (hrow : ∀ y, (row y).natDegree ≤ 4)
    (hcol : ∀ x, (col x).natDegree ≤ 4)
    (hE : #(rowColDisagree Finset.univ Finset.univ row col) < 16) :
    ∃ Q : (Cslib.BinaryField 4)[X][Y],
      (swap Q).natDegree ≤ 4 ∧
      Q.natDegree ≤ 4 ∧
      #(Finset.univ.filter fun y => Q.eval (C y) ≠ row y) ≤ 3 ∧
      #(Finset.univ.filter fun x => Q.map (evalRingHom x) ≠ col x) ≤ 3 := by
  have hcard : #(Finset.univ : Finset (Cslib.BinaryField 4)) = 16 := by
    simpa using Cslib.BinaryField.card (by decide : (4 : ℕ) ≠ 0)
  exact exists_bivariate_of_rowCol_disagree_lt (d₁ := 4) (d₂ := 4) (e₁ := 3) (e₂ := 3)
    (fun y _ => hrow y) (fun x _ => hcol x) (by rw [hcard]; decide) hE

/-- Concrete non-vacuous witness over `Cslib.BinaryField 4` (`16 × 16` full grid,
`d₁ = d₂ = 3`, `e₁ = e₂ = 4`, `16 * 7 + 16 * 7 = 224 < 256`, `#E = 16 < 25 = (4 + 1) * (4 + 1)`),
recovering from an entire corrupted row (`row 0 = 1`, all other rows and columns `0`). -/
example :
    ∃ Q : (Cslib.BinaryField 4)[X][Y],
      (swap Q).natDegree ≤ 3 ∧
      Q.natDegree ≤ 3 ∧
      #(Finset.univ.filter fun y : Cslib.BinaryField 4 =>
          Q.eval (C y) ≠ (if y = 0 then (1 : (Cslib.BinaryField 4)[X]) else 0)) ≤ 4 ∧
      #(Finset.univ.filter fun x : Cslib.BinaryField 4 =>
          Q.map (evalRingHom x) ≠ (0 : (Cslib.BinaryField 4)[X])) ≤ 4 := by
  have hcard : #(Finset.univ : Finset (Cslib.BinaryField 4)) = 16 := by
    simpa using Cslib.BinaryField.card (by decide : (4 : ℕ) ≠ 0)
  let row : Cslib.BinaryField 4 → (Cslib.BinaryField 4)[X] := fun y => if y = 0 then 1 else 0
  let col : Cslib.BinaryField 4 → (Cslib.BinaryField 4)[X] := fun _ => 0
  refine exists_bivariate_of_rowCol_disagree_lt (d₁ := 3) (d₂ := 3) (e₁ := 4) (e₂ := 4)
    (fun y _ => by split_ifs <;> simp) (fun _ _ => by simp)
    (by rw [hcard]; decide) ?_
  have hsub : rowColDisagree Finset.univ Finset.univ row col ⊆
      (Finset.univ : Finset (Cslib.BinaryField 4)).image
        fun x => (x, (0 : Cslib.BinaryField 4)) := by
    intro ⟨x, y⟩ hp
    rw [rowColDisagree, Finset.mem_filter] at hp
    by_cases hy : y = 0
    · subst hy; exact Finset.mem_image_of_mem _ (Finset.mem_univ x)
    · exfalso; apply hp.2; simp [row, col, hy]
  exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans_lt (by rw [hcard]; decide)

/-- Concrete non-vacuous characteristic-`2` witness over `Cslib.BinaryField 4` (`16 × 16` full grid,
`d₁ = d₂ = 1`, `e₁ = e₂ = 5`, `16 * 6 + 16 * 6 = 192 < 256`, `#E ≤ 30 < 36`) where both row `0`
and column `0` are simultaneously corrupted to `1`, recovering the unique `Q` together with its
joint linear-in-`#E` bound. -/
example :
    let row : Cslib.BinaryField 4 → (Cslib.BinaryField 4)[X] := fun y => if y = 0 then 1 else 0
    let col : Cslib.BinaryField 4 → (Cslib.BinaryField 4)[X] := fun x => if x = 0 then 1 else 0
    ∃! Q : (Cslib.BinaryField 4)[X][Y],
      (swap Q).natDegree ≤ 1 ∧
      Q.natDegree ≤ 1 ∧
      #(Finset.univ.filter fun y => Q.eval (C y) ≠ row y) ≤ 5 ∧
      #(Finset.univ.filter fun x => Q.map (evalRingHom x) ≠ col x) ≤ 5 ∧
      #(Finset.univ.filter fun y => Q.eval (C y) ≠ row y) *
          (#(Finset.univ : Finset (Cslib.BinaryField 4)) - 1 - 5) +
        #(Finset.univ.filter fun x => Q.map (evalRingHom x) ≠ col x) *
          (#(Finset.univ : Finset (Cslib.BinaryField 4)) - 1 - 5) ≤
        #(rowColDisagree Finset.univ Finset.univ row col) := by
  intro row col
  have hcard : #(Finset.univ : Finset (Cslib.BinaryField 4)) = 16 := by
    simpa using Cslib.BinaryField.card (by decide : (4 : ℕ) ≠ 0)
  refine exists_unique_bivariate_of_rowCol_disagree_lt (d₁ := 1) (d₂ := 1) (e₁ := 5) (e₂ := 5)
    (fun y _ => by dsimp only [row]; split_ifs <;> simp)
    (fun x _ => by dsimp only [col]; split_ifs <;> simp)
    (by rw [hcard]; decide) ?_
  have hsub : rowColDisagree Finset.univ Finset.univ row col ⊆
      (((Finset.univ : Finset (Cslib.BinaryField 4)).erase 0).image fun x => (x, 0)) ∪
        (((Finset.univ : Finset (Cslib.BinaryField 4)).erase 0).image fun y => (0, y)) := by
    intro ⟨x, y⟩ hp
    rw [rowColDisagree, Finset.mem_filter] at hp
    by_cases hx0 : x = 0
    · subst hx0
      by_cases hy0 : y = 0
      · subst hy0; exfalso; apply hp.2; simp [row, col]
      · exact Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ y⟩))
    · by_cases hy0 : y = 0
      · subst hy0
        exact Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩))
      · exfalso; apply hp.2; simp [row, col, hx0, hy0]
  have hcard_erase : #((Finset.univ : Finset (Cslib.BinaryField 4)).erase 0) = 15 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), hcard]
  have hle : #(rowColDisagree Finset.univ Finset.univ row col) ≤ 30 := by
    calc #(rowColDisagree Finset.univ Finset.univ row col)
        ≤ #((((Finset.univ : Finset (Cslib.BinaryField 4)).erase 0).image fun x => (x, 0)) ∪
            (((Finset.univ : Finset (Cslib.BinaryField 4)).erase 0).image fun y => (0, y))) :=
          Finset.card_le_card hsub
      _ ≤ #(((Finset.univ : Finset (Cslib.BinaryField 4)).erase 0).image fun x => (x, 0)) +
            #(((Finset.univ : Finset (Cslib.BinaryField 4)).erase 0).image fun y => (0, y)) :=
          Finset.card_union_le _ _
      _ ≤ #((Finset.univ : Finset (Cslib.BinaryField 4)).erase 0) +
            #((Finset.univ : Finset (Cslib.BinaryField 4)).erase 0) :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 30 := by rw [hcard_erase]
  omega

end CslibFrontierTests.PolishchukSpielman
