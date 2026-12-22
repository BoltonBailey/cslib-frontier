/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Algebra.EngelLieCartanAndSl2Representations
import Mathlib.Algebra.Field.ZMod

/-!
# Smoke Tests and Axiom Audits for Engel, Lie, Cartan, and `sl_2` Representation Theory

Concrete binder-free witnesses exercising every pillar with nontrivial non-upper/non-nilpotent
inputs and full direction/conjunct coverage (Engel on strictly lower-triangular matrices, Lie on
non-nilpotent lower-triangular matrices over `AlgebraicClosure ℚ`, modular prime failures at
`p = 2, 3` including `AlgebraicClosure (ZMod 2)`, both directions of Cartan's trace and Killing
solvability criteria, semisimple `[L, L] = L` and simple-ideal decomposition, explicit
`sl (Fin 2) ℚ` / `strictUpperTri ℚ 3` / `sl (Fin 3) (ZMod 3)` witnesses, `Sl2Rep`–`LieModule`
bridge, Weyl/Hard Lefschetz/classification/Clebsch–Gordan, and `BoxPartition` equivalence +
`q`-binomial unimodality), plus a zero-axiom `#print axioms` guard on `qBinomCoeff`.
-/

assert_not_exists Real
assert_not_exists Complex

set_option linter.privateModule false

namespace Cslib.Algebra.LieAndSl2.Tests

open Cslib.Algebra.LieAndSl2

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Engel's theorem on nontrivial strictly lower-triangular matrices & sharpness -/

/-- Strictly lower-triangular `3 × 3` matrices over `ℚ` (NOT already upper-triangular). -/
private def strictLowerTri3Rat : LieSubalgebra ℚ (Matrix (Fin 3) (Fin 3) ℚ) where
  carrier := {X | ∀ i j : Fin 3, i ≤ j → X i j = 0}
  add_mem' hx hy i j hij := by simp only [Matrix.add_apply, hx i j hij, hy i j hij, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' _ _ hx i j hij := by simp only [Matrix.smul_apply, hx i j hij, smul_zero]
  lie_mem' {X Y} hX hY i j hij := by
    change (X * Y - Y * X) i j = 0
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    have h1 : ∑ m : Fin 3, X i m * Y m j = 0 := Finset.sum_eq_zero fun m _ => by
      by_cases hm : i ≤ m
      · rw [hX i m hm, zero_mul]
      · rw [hY m j (le_trans (le_of_not_ge hm) hij), mul_zero]
    have h2 : ∑ m : Fin 3, Y i m * X m j = 0 := Finset.sum_eq_zero fun m _ => by
      by_cases hm : i ≤ m
      · rw [hY i m hm, zero_mul]
      · rw [hX m j (le_trans (le_of_not_ge hm) hij), mul_zero]
    rw [h1, h2, sub_self]

/-- Engel's theorem on `strictLowerTri3Rat` (forcing nontrivial `P ≠ 1` conjugation) and sharpness
on `strictUpperTri` over both `ℚ` and `ZMod 2`. -/
example :
    (∃ v : Fin 3 → ℚ, v ≠ 0 ∧ ∀ X ∈ strictLowerTri3Rat, X.mulVec v = 0) ∧
    (∃ P : Matrix.GeneralLinearGroup (Fin 3) ℚ, P ≠ 1 ∧
      ∀ X ∈ strictLowerTri3Rat, ∀ i j : Fin 3, j ≤ i → ((P⁻¹).val * X * P.val) i j = 0) ∧
    Module.finrank ℚ strictLowerTri3Rat ≤ 3 ∧
    LieModule.lowerCentralSeries ℚ strictLowerTri3Rat strictLowerTri3Rat 2 = ⊥ ∧
    Module.finrank ℚ (strictUpperTri ℚ 3) = 3 ∧
    LieModule.lowerCentralSeries ℚ (strictUpperTri ℚ 3) (strictUpperTri ℚ 3) 1 ≠ ⊥ ∧
    Module.finrank (ZMod 2) (strictUpperTri (ZMod 2) 3) = 3 ∧
    LieModule.lowerCentralSeries (ZMod 2) (strictUpperTri (ZMod 2) 3)
      (strictUpperTri (ZMod 2) 3) 2 = ⊥ := by
  have hnil : ∀ X ∈ strictLowerTri3Rat, IsNilpotent X := fun X hX => by
    refine ⟨3, ?_⟩
    ext i j
    simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_apply, Matrix.zero_apply,
      Fin.sum_univ_three]
    have h00 : X 0 0 = 0 := hX 0 0 le_rfl
    have h01 : X 0 1 = 0 := hX 0 1 (by decide)
    have h02 : X 0 2 = 0 := hX 0 2 (by decide)
    have h11 : X 1 1 = 0 := hX 1 1 le_rfl
    have h12 : X 1 2 = 0 := hX 1 2 (by decide)
    have h22 : X 2 2 = 0 := hX 2 2 le_rfl
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h02, h11, h12, h22]
  obtain ⟨hvec, ⟨P, hP⟩, hdim, hlcs⟩ := engel_matrix_triangularization strictLowerTri3Rat hnil
  have hPne : P ≠ 1 := by
    intro h1
    have hmem : Matrix.single (1 : Fin 3) 0 (1 : ℚ) ∈ strictLowerTri3Rat := by
      intro i j hij
      simp only [Matrix.single, Matrix.of_apply]
      exact ite_eq_right fun h => by rcases h with ⟨rfl, rfl⟩; exact absurd hij (by decide)
    have h0 := hP _ hmem 1 0 (by decide)
    rw [h1, inv_one] at h0
    simp at h0
  have hsQ := engel_strictUpperTri_sharp ℚ 3
  have hs2 := engel_strictUpperTri_sharp (ZMod 2) 3
  have hm2 := engel_matrix_triangularization (strictUpperTri (ZMod 2) 3)
    fun X hX => ⟨3, hs2.right.left X hX⟩
  exact ⟨hvec (by decide), ⟨P, hPne, hP⟩, hdim, hlcs, hsQ.right.right.left,
    hsQ.right.right.right (by decide), hs2.right.right.left, hm2.right.right.right⟩

/-! ### 2. Lie's theorem on non-nilpotent lower-triangular matrices vs. modular failures -/

/-- All lower-triangular `2 × 2` matrices over `K` (non-upper-triangular AND non-nilpotent!). -/
private def lowerTri2 (K : Type*) [Field K] : LieSubalgebra K (Matrix (Fin 2) (Fin 2) K) where
  carrier := {X | ∀ i j : Fin 2, i < j → X i j = 0}
  add_mem' hx hy i j hij := by simp only [Matrix.add_apply, hx i j hij, hy i j hij, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' _ _ hx i j hij := by simp only [Matrix.smul_apply, hx i j hij, smul_zero]
  lie_mem' {X Y} hX hY i j hij := by
    change (X * Y - Y * X) i j = 0
    have h01X : X 0 1 = 0 := hX 0 1 (by decide)
    have h01Y : Y 0 1 = 0 := hY 0 1 (by decide)
    fin_cases i <;> fin_cases j
    · exact absurd hij (by decide)
    · simp [Matrix.mul_apply, Fin.sum_univ_two, h01X, h01Y]
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)

private lemma lowerTri2_isSolvable (K : Type*) [Field K] :
    LieAlgebra.IsSolvable (lowerTri2 K) := by
  refine (LieAlgebra.isSolvable_iff K (lowerTri2 K)).mpr ⟨2, ?_⟩
  have hder1 : ∀ Z : lowerTri2 K, Z ∈ LieAlgebra.derivedSeries K (lowerTri2 K) 1 →
      Z.val 0 0 = 0 ∧ Z.val 0 1 = 0 ∧ Z.val 1 1 = 0 := by
    intro Z hZ
    have hbr : ∀ A B : lowerTri2 K,
        ⁅A, B⁆.val 0 0 = 0 ∧ ⁅A, B⁆.val 0 1 = 0 ∧ ⁅A, B⁆.val 1 1 = 0 := fun A B => by
      have hA : A.val 0 1 = 0 := A.property 0 1 (by decide)
      have hB : B.val 0 1 = 0 := B.property 0 1 (by decide)
      change (A.val * B.val - B.val * A.val) 0 0 = 0 ∧
        (A.val * B.val - B.val * A.val) 0 1 = 0 ∧ (A.val * B.val - B.val * A.val) 1 1 = 0
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, hA, hB, mul_zero, zero_mul,
        add_zero, zero_add]
      refine ⟨by ring, sub_self 0, by ring⟩
    let J : LieIdeal K (lowerTri2 K) :=
      { carrier := {A : lowerTri2 K | A.val 0 0 = 0 ∧ A.val 0 1 = 0 ∧ A.val 1 1 = 0}
        add_mem' := fun {A B} hA hB =>
          ⟨by change A.val 0 0 + B.val 0 0 = 0; rw [hA.1, hB.1, add_zero],
           by change A.val 0 1 + B.val 0 1 = 0; rw [hA.2.1, hB.2.1, add_zero],
           by change A.val 1 1 + B.val 1 1 = 0; rw [hA.2.2, hB.2.2, add_zero]⟩
        zero_mem' := ⟨rfl, rfl, rfl⟩
        smul_mem' := fun c {A} hA =>
          ⟨by change c * A.val 0 0 = 0; rw [hA.1, mul_zero],
           by change c * A.val 0 1 = 0; rw [hA.2.1, mul_zero],
           by change c * A.val 1 1 = 0; rw [hA.2.2, mul_zero]⟩
        lie_mem := fun {A B} _ => hbr A B }
    have hle : LieAlgebra.derivedSeries K (lowerTri2 K) 1 ≤ J := by
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieAlgebra.derivedSeriesOfIdeal_zero, ← LieSubmodule.toSubmodule_le_toSubmodule,
        LieSubmodule.lieIdeal_oper_eq_linear_span]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨a, b, rfl⟩
      exact hbr a.val b.val
    exact hle hZ
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    ← LieAlgebra.derivedSeries_def, ← LieSubmodule.toSubmodule_eq_bot,
    LieSubmodule.lieIdeal_oper_eq_linear_span, eq_bot_iff]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a, b, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_bot]
  have ha := hder1 a.val a.property
  have hb := hder1 b.val b.property
  apply Subtype.ext; ext i j
  change (a.val.val * b.val.val - b.val.val * a.val.val) i j = 0
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]

/-- Lie's theorem upper-triangularizes non-nilpotent `lowerTri2 (AlgebraicClosure ℚ)` (forcing
nontrivial `P ≠ 1` and verifying common eigenvector, dimension bound, and `[L, L]` nilpotency). -/
example :
    let Kbar := AlgebraicClosure ℚ
    (∃ (v : Fin 2 → Kbar) (wt : lowerTri2 Kbar →ₗ[Kbar] Kbar),
      v ≠ 0 ∧ ∀ X : lowerTri2 Kbar, X.val.mulVec v = wt X • v) ∧
    (∃ P : Matrix.GeneralLinearGroup (Fin 2) Kbar, P ≠ 1 ∧
      ∀ X ∈ lowerTri2 Kbar, ∀ i j : Fin 2, j < i → ((P⁻¹).val * X * P.val) i j = 0) ∧
    Module.finrank Kbar (lowerTri2 Kbar) ≤ 3 ∧
    (∀ Z ∈ LieAlgebra.derivedSeries Kbar (lowerTri2 Kbar) 1, Z.val ^ 2 = 0) := by
  let Kbar := AlgebraicClosure ℚ
  have : LieAlgebra.IsSolvable (lowerTri2 Kbar) := lowerTri2_isSolvable Kbar
  obtain ⟨heig, ⟨P, hP⟩, hdim, hder⟩ := lie_solvable_triangularization (lowerTri2 Kbar)
  have hPne : P ≠ 1 := by
    intro h1
    have hmem : Matrix.single (1 : Fin 2) 0 (1 : Kbar) ∈ lowerTri2 Kbar := by
      intro i j hij
      simp only [Matrix.single, Matrix.of_apply]
      exact ite_eq_right fun h => by rcases h with ⟨rfl, rfl⟩; exact absurd hij (by decide)
    have h0 := hP _ hmem 1 0 (by decide)
    rw [h1, inv_one] at h0
    simp at h0
  exact ⟨heig (by decide), ⟨P, hPne, hP⟩, hdim, hder⟩

/-- Concrete prime-characteristic counterexamples to Lie's theorem at `p = 2` (both `ZMod 2` and
algebraically closed `AlgebraicClosure (ZMod 2)`, including non-nilpotent commutator) and
`p = 3` (`ZMod 3`). -/
example :
    (let L₂ := LieSubalgebra.lieSpan (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2))
       {modularShiftMat (ZMod 2) 2, modularDiagMat (ZMod 2) 2}
     Module.finrank (ZMod 2) L₂ = 2 ∧ LieAlgebra.derivedSeries (ZMod 2) L₂ 2 = ⊥ ∧
       (¬ ∃ v : Fin 2 → ZMod 2, v ≠ 0 ∧ ∀ X ∈ L₂, ∃ c : ZMod 2, X.mulVec v = c • v) ∧
       ∃ Z ∈ LieAlgebra.derivedSeries (ZMod 2) L₂ 1, Z.val ^ 2 ≠ 0) ∧
    (let Kbar := AlgebraicClosure (ZMod 2)
     let Lbar := LieSubalgebra.lieSpan Kbar (Matrix (Fin 2) (Fin 2) Kbar)
       {modularShiftMat Kbar 2, modularDiagMat Kbar 2}
     Module.finrank Kbar Lbar = 2 ∧ LieAlgebra.derivedSeries Kbar Lbar 2 = ⊥ ∧
       (¬ ∃ v : Fin 2 → Kbar, v ≠ 0 ∧ ∀ X ∈ Lbar, ∃ c : Kbar, X.mulVec v = c • v) ∧
       ∃ Z ∈ LieAlgebra.derivedSeries Kbar Lbar 1, Z.val ^ 2 ≠ 0) ∧
    (let L₃ := LieSubalgebra.lieSpan (ZMod 3) (Matrix (Fin 3) (Fin 3) (ZMod 3))
       {modularDerivMat (ZMod 3) 3, modularMulMat (ZMod 3) 3, 1}
     Module.finrank (ZMod 3) L₃ = 3 ∧ LieModule.lowerCentralSeries (ZMod 3) L₃ L₃ 2 = ⊥ ∧
       ¬ ∃ v : Fin 3 → ZMod 3, v ≠ 0 ∧ ∀ X ∈ L₃, ∃ c : ZMod 3, X.mulVec v = c • v) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 := lie_theorem_fails_every_prime_char Nat.prime_two (ZMod 2)
  have h2bar := lie_theorem_fails_every_prime_char Nat.prime_two (AlgebraicClosure (ZMod 2))
  have h3 := lie_theorem_fails_every_prime_char Nat.prime_three (ZMod 3)
  exact ⟨h2.left, h2bar.left, h3.right⟩

/-! ### 3. Cartan's criteria (`.mp`/`.mpr`), semisimple decomposition, and explicit witnesses -/

/-- Exercises BOTH directions of `cartan_matrix_solvable_iff_trace_eq_zero` and
`cartan_isSolvable_iff_killingForm_eq_zero`, ALL conjuncts of
`semisimple_derivedSeries_one_eq_top_and_decomp`, and ALL explicit witnesses of
`cartan_sl2_heisenberg_and_sl3_charThree_witnesses`. -/
example :
    (∀ X : lowerTri2 ℚ, ∀ Y ∈ LieAlgebra.derivedSeries ℚ (lowerTri2 ℚ) 1,
      (X.val * Y.val).trace = 0) ∧
    LieAlgebra.IsSolvable (strictUpperTri ℚ 3) ∧
    (∀ x : strictUpperTri ℚ 3, ∀ y ∈ LieAlgebra.derivedSeries ℚ (strictUpperTri ℚ 3) 1,
      killingForm ℚ (strictUpperTri ℚ 3) x y = 0) ∧
    ¬ LieAlgebra.IsSolvable (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) ∧
    (LieAlgebra.derivedSeries ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) 1 = ⊤ ∧
      ∃ (r : ℕ) (S : Fin r → LieIdeal ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ)),
        (∀ i : Fin r, IsAtom (S i) ∧ LieAlgebra.IsSimple ℚ (S i)) ∧
        (⨆ i : Fin r, S i) = ⊤ ∧
        ∀ i : Fin r, Disjoint (S i) (⨆ j : Fin r, if j = i then ⊥ else S j)) ∧
    ((Matrix.of fun i j =>
        killingForm ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ)
          (![sl2BasisE ℚ, sl2BasisF ℚ, sl2BasisH ℚ] i)
          (![sl2BasisE ℚ, sl2BasisF ℚ, sl2BasisH ℚ] j)).det = -128 ∧
      LieAlgebra.IsKilling ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) ∧
      LieAlgebra.IsSimple ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ)) ∧
    (LieModule.lowerCentralSeries ℚ (strictUpperTri ℚ 3) (strictUpperTri ℚ 3) 1 ≠ ⊥ ∧
      LieModule.lowerCentralSeries ℚ (strictUpperTri ℚ 3) (strictUpperTri ℚ 3) 2 = ⊥ ∧
      LieRing.IsNilpotent (strictUpperTri ℚ 3) ∧
      ¬ LieAlgebra.HasTrivialRadical ℚ (strictUpperTri ℚ 3) ∧
      killingForm ℚ (strictUpperTri ℚ 3) = 0) ∧
    (Module.finrank (ZMod 3) (LieAlgebra.SpecialLinear.sl (Fin 3) (ZMod 3)) = 8 ∧
      LieAlgebra.derivedSeries (ZMod 3) (LieAlgebra.SpecialLinear.sl (Fin 3) (ZMod 3)) 1 = ⊤ ∧
      ¬ LieAlgebra.IsSolvable (LieAlgebra.SpecialLinear.sl (Fin 3) (ZMod 3)) ∧
      killingForm (ZMod 3) (LieAlgebra.SpecialLinear.sl (Fin 3) (ZMod 3)) = 0) := by
  obtain ⟨hsl2, hheis, hsl3⟩ := cartan_sl2_heisenberg_and_sl3_charThree_witnesses ℚ
  -- Matrix Cartan `.mp` on non-nilpotent solvable `lowerTri2 ℚ`:
  have htr_lt2 : ∀ X : lowerTri2 ℚ, ∀ Y ∈ LieAlgebra.derivedSeries ℚ (lowerTri2 ℚ) 1,
      (X.val * Y.val).trace = 0 :=
    (cartan_matrix_solvable_iff_trace_eq_zero (lowerTri2 ℚ)).mp (lowerTri2_isSolvable ℚ)
  -- Killing Cartan `.mpr` on `strictUpperTri ℚ 3`:
  have hsolv_heis : LieAlgebra.IsSolvable (strictUpperTri ℚ 3) :=
    (cartan_isSolvable_iff_killingForm_eq_zero (K := ℚ) (L := strictUpperTri ℚ 3)).mpr
      fun x y _ => by rw [hheis.right.right.right.right]; rfl
  -- Killing Cartan `.mp` on `strictUpperTri ℚ 3`:
  have hkill_heis_mp : ∀ x : strictUpperTri ℚ 3,
      ∀ y ∈ LieAlgebra.derivedSeries ℚ (strictUpperTri ℚ 3) 1,
      killingForm ℚ (strictUpperTri ℚ 3) x y = 0 :=
    (cartan_isSolvable_iff_killingForm_eq_zero (K := ℚ) (L := strictUpperTri ℚ 3)).mp hsolv_heis
  -- Matrix Cartan `.mp` contrapositive on `sl (Fin 2) ℚ`:
  have hnsolv_sl2 : ¬ LieAlgebra.IsSolvable (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) := by
    intro hsolv
    have htr0 := (cartan_matrix_solvable_iff_trace_eq_zero
      (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ)).mp hsolv (sl2BasisH ℚ) (sl2BasisH ℚ)
      (hsl2.right.right.right ▸ LieSubmodule.mem_top _)
    have htr2 : ((sl2BasisH ℚ).val * (sl2BasisH ℚ).val).trace = 2 := by
      simp [sl2BasisH, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    rw [htr2] at htr0
    exact (by norm_num : (2 : ℚ) ≠ 0) htr0
  -- Semisimple `[L, L] = L` and finite simple-ideal direct-sum decomposition on `sl (Fin 2) ℚ`:
  have : LieAlgebra.IsSimple ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) := hsl2.right.right.left
  have hdecomp := semisimple_derivedSeries_one_eq_top_and_decomp
    (K := ℚ) (L := LieAlgebra.SpecialLinear.sl (Fin 2) ℚ)
  exact ⟨htr_lt2, hsolv_heis, hkill_heis_mp, hnsolv_sl2, hdecomp,
    ⟨hsl2.left, hsl2.right.left, hsl2.right.right.left⟩, hheis, hsl3 (ZMod 3)⟩

/-- Direct check of the `.mpr` direction of `cartan_matrix_solvable_iff_trace_eq_zero`:
deduce `LieAlgebra.IsSolvable (strictUpperTri ℚ 3)` from the vanishing matrix trace condition
`(X.val * Y.val).trace = 0` on `strictUpperTri ℚ 3 × [strictUpperTri ℚ 3, strictUpperTri ℚ 3]`. -/
example : LieAlgebra.IsSolvable (strictUpperTri ℚ 3) :=
  (cartan_matrix_solvable_iff_trace_eq_zero (strictUpperTri ℚ 3)).mpr fun X Y _ => by
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h : k ≤ i
    · rw [X.property i k h, zero_mul]
    · rw [Y.property k i (le_of_not_ge h), mul_zero]

/-! ### 4. `sl_2(ℚ)` bridge, Weyl, Hard Lefschetz, classification, Clebsch–Gordan, `q`-binomial -/

/-- `Sl2Rep`–`LieModule` bridge, `@[simp]` coordinate formulas for `sl2StdRep`, irreducibility,
Weyl complete reducibility, Hard Lefschetz, unimodality, and classification on `sl2StdRep ℚ 2`. -/
example :
    (Sl2Rep.equivLieHom ℚ (Fin 3 → ℚ)).symm (Sl2Rep.equivLieHom ℚ (Fin 3 → ℚ) (sl2StdRep ℚ 2)) =
      sl2StdRep ℚ 2 ∧
    ((Sl2Rep.ofLieModule ℚ (Matrix (Fin 2) (Fin 2) ℚ)).IsSubrep
        (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ).toSubmodule ∧
      (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ).toSubmodule ≠ ⊥ ∧
      (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ).toSubmodule ≠ ⊤) ∧
    (¬ (Sl2Rep.ofLieModule ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ)).IsSubrep
        (Submodule.span ℚ ({sl2BasisH ℚ} : Set (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ)))) ∧
    (sl2StdRep ℚ 2).H (Pi.single 0 1) 0 = 2 ∧
    (∀ W : Submodule ℚ (Fin 3 → ℚ), (sl2StdRep ℚ 2).IsSubrep W → W = ⊥ ∨ W = ⊤) ∧
    (Module.finrank ℚ ((sl2StdRep ℚ 2).weightSpace 2) = 1 ∧
      Module.finrank ℚ ((sl2StdRep ℚ 2).weightSpace 0) = 1 ∧
      Module.finrank ℚ ((sl2StdRep ℚ 2).weightSpace (-2)) = 1 ∧
      (sl2StdRep ℚ 2).weightSpace 1 = ⊥) ∧
    (∀ W : Submodule ℚ (Fin 3 → ℚ), (sl2StdRep ℚ 2).IsSubrep W →
      ∃ U : Submodule ℚ (Fin 3 → ℚ), (sl2StdRep ℚ 2).IsSubrep U ∧ IsCompl W U) ∧
    (⨆ w : ℤ, (sl2StdRep ℚ 2).weightSpace w) = ⊤ ∧
    ((∀ v ∈ (sl2StdRep ℚ 2).weightSpace (-2), ((sl2StdRep ℚ 2).E ^ 2) v = 0 → v = 0) ∧
      (∀ u ∈ (sl2StdRep ℚ 2).weightSpace 2,
        ∃ v ∈ (sl2StdRep ℚ 2).weightSpace (-2), ((sl2StdRep ℚ 2).E ^ 2) v = u) ∧
      Module.finrank ℚ ((sl2StdRep ℚ 2).weightSpace (-2)) =
        Module.finrank ℚ ((sl2StdRep ℚ 2).weightSpace 2)) ∧
    (Module.finrank ℚ ((sl2StdRep ℚ 2).weightSpace (-2)) ≤
      Module.finrank ℚ ((sl2StdRep ℚ 2).weightSpace 0) ∧
      Module.finrank ℚ ((sl2StdRep ℚ 2).weightSpace 2) ≤
        Module.finrank ℚ ((sl2StdRep ℚ 2).weightSpace 0)) ∧
    (∃ φ : (Fin (Module.finrank ℚ (Fin 3 → ℚ) - 1 + 1) → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ),
      (∀ x, φ ((sl2StdRep ℚ (Module.finrank ℚ (Fin 3 → ℚ) - 1)).E x) = (sl2StdRep ℚ 2).E (φ x)) ∧
      (∀ x, φ ((sl2StdRep ℚ (Module.finrank ℚ (Fin 3 → ℚ) - 1)).F x) = (sl2StdRep ℚ 2).F (φ x)) ∧
      ∀ x, φ ((sl2StdRep ℚ (Module.finrank ℚ (Fin 3 → ℚ) - 1)).H x) = (sl2StdRep ℚ 2).H (φ x)) := by
  have hirr := sl2StdRep_irred_and_weights ℚ 2
  have hrep := sl2Rep_weyl_lefschetz_and_classification (sl2StdRep ℚ 2)
  have hfin3 : 1 ≤ Module.finrank ℚ (Fin 3 → ℚ) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; decide
  have hsub_sl2 : (Sl2Rep.ofLieModule ℚ (Matrix (Fin 2) (Fin 2) ℚ)).IsSubrep
      (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ).toSubmodule :=
    (Sl2Rep.isSubrep_ofLieModule_iff (K := ℚ) (V := Matrix (Fin 2) (Fin 2) ℚ)
      (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ).toSubmodule).mpr fun x v hv =>
      (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ).lie_mem x.property hv
  have hsl2_ne_bot : (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ).toSubmodule ≠ ⊥ := by
    intro h
    have hmem : (sl2BasisH ℚ).val ∈ (⊥ : Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :=
      h ▸ (sl2BasisH ℚ).property
    rw [Submodule.mem_bot] at hmem
    have h00 := congrFun (congrFun hmem 0) 0
    simp [sl2BasisH] at h00
  have hsl2_ne_top : (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ).toSubmodule ≠ ⊤ := by
    intro h
    have hmem : (1 : Matrix (Fin 2) (Fin 2) ℚ) ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℚ := by
      change (1 : Matrix (Fin 2) (Fin 2) ℚ) ∈ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ).toSubmodule
      rw [h]; exact Submodule.mem_top
    have htr : (1 : Matrix (Fin 2) (Fin 2) ℚ).trace = 0 := hmem
    simp [Matrix.trace] at htr
  have hnot_sub_H : ¬ (Sl2Rep.ofLieModule ℚ (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ)).IsSubrep
      (Submodule.span ℚ ({sl2BasisH ℚ} : Set (LieAlgebra.SpecialLinear.sl (Fin 2) ℚ))) := by
    intro hsub
    have hbr := (Sl2Rep.isSubrep_ofLieModule_iff (K := ℚ)
      (V := LieAlgebra.SpecialLinear.sl (Fin 2) ℚ) _).mp hsub
      (sl2BasisE ℚ) (sl2BasisH ℚ) (Submodule.subset_span rfl)
    rw [Submodule.mem_span_singleton] at hbr
    obtain ⟨c, hc⟩ := hbr
    have h01 := congrFun (congrFun (congrArg Subtype.val hc) 0) 1
    change (c • (sl2BasisH ℚ).val) 0 1 =
      ((sl2BasisE ℚ).val * (sl2BasisH ℚ).val - (sl2BasisH ℚ).val * (sl2BasisE ℚ).val) 0 1 at h01
    simp [sl2BasisE, sl2BasisH, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  refine ⟨(Sl2Rep.equivLieHom ℚ (Fin 3 → ℚ)).left_inv (sl2StdRep ℚ 2),
    ⟨hsub_sl2, hsl2_ne_bot, hsl2_ne_top⟩, hnot_sub_H,
    by simp, hirr.left,
    ⟨hirr.right.left 0, hirr.right.left 1, hirr.right.left 2, hirr.right.right 1 fun ⟨j, hj⟩ => by
      fin_cases j <;> simp at hj⟩,
    hrep.left, hrep.right.left,
    ⟨(hrep.right.right.left 2).right.left, (hrep.right.right.left 2).right.right.left,
      (hrep.right.right.left 2).right.right.right⟩,
    ⟨(hrep.right.right.right.left (-2) (by decide)).right,
      (hrep.right.right.right.right.left 0 (by decide)).right⟩,
    hrep.right.right.right.right.right ⟨hfin3, hirr.left⟩⟩

/-- Full Clebsch–Gordan decomposition `V(2) ⊗ V(1) ≅ V(3) ⊕ V(1)` checking Leibniz action,
weight multiplicities, direct-sum span, subrep invariance, disjointness, and factor isomorphisms. -/
example :
    ∃ (ρ : Sl2Rep ℚ (Fin 3 × Fin 2 → ℚ))
      (S : Fin 2 → Submodule ℚ (Fin 3 × Fin 2 → ℚ)),
      (∀ (u : Fin 3 → ℚ) (v : Fin 2 → ℚ),
        ρ.E (fun p => u p.fst * v p.snd) =
          (fun p => (sl2StdRep ℚ 2).E u p.fst * v p.snd + u p.fst * (sl2StdRep ℚ 1).E v p.snd) ∧
        ρ.F (fun p => u p.fst * v p.snd) =
          (fun p => (sl2StdRep ℚ 2).F u p.fst * v p.snd + u p.fst * (sl2StdRep ℚ 1).F v p.snd) ∧
        ρ.H (fun p => u p.fst * v p.snd) =
          (fun p => (sl2StdRep ℚ 2).H u p.fst * v p.snd + u p.fst * (sl2StdRep ℚ 1).H v p.snd)) ∧
      Module.finrank ℚ (ρ.weightSpace 3) = 1 ∧
      Module.finrank ℚ (ρ.weightSpace 1) = 2 ∧
      (⨆ j : Fin 2, S j) = ⊤ ∧
      (∀ j : Fin 2,
        ρ.IsSubrep (S j) ∧
        Disjoint (S j) (⨆ i : Fin 2, if i = j then ⊥ else S i) ∧
        ∃ φ : (Fin (2 + 1 - 2 * j.val + 1) → ℚ) ≃ₗ[ℚ] S j,
          (∀ x, (φ ((sl2StdRep ℚ (2 + 1 - 2 * j.val)).E x)).val = ρ.E (φ x).val) ∧
          (∀ x, (φ ((sl2StdRep ℚ (2 + 1 - 2 * j.val)).F x)).val = ρ.F (φ x).val) ∧
          ∀ x, (φ ((sl2StdRep ℚ (2 + 1 - 2 * j.val)).H x)).val = ρ.H (φ x).val) ∧
      (2 + 1) * (1 + 1) = ∑ j : Fin 2, (2 + 1 - 2 * j.val + 1) := by
  obtain ⟨ρ, S, hleib, hwt, htop, hfac, hsum⟩ := sl2_clebsch_gordan_decomposition ℚ 2 1
  refine ⟨ρ, S, hleib, ?_, ?_, htop, hfac, hsum⟩
  · rw [hwt 3]; decide
  · rw [hwt 1]; decide

/-- Exact values of `[6 choose 3]_q`, concrete `BoxPartition 3 3 4` witness, `BoxPartition`
equivalence, subset count, and full symmetry/unimodality from
`sylvester_stanley_qBinomCoeff_unimodal`. -/
example :
    (List.range 10).map (qBinomCoeff 6 3) = [1, 1, 2, 3, 3, 3, 3, 2, 1, 1] ∧
    Nonempty (BoxPartition 3 3 4) ∧
    Nonempty (BoxPartition 3 3 2 ≃
      {S : Finset (Fin 6) // S.card = 3 ∧ (∑ s ∈ S, s.val) = 2 + 3 * (3 - 1) / 2}) ∧
    ((Finset.univ : Finset (Finset (Fin 6))).filter fun S =>
      S.card = 3 ∧ (∑ s ∈ S, s.val) = 2 + 3 * (3 - 1) / 2).card = qBinomCoeff 6 3 2 ∧
    qBinomCoeff 6 3 2 = qBinomCoeff 6 3 7 ∧
    qBinomCoeff 6 3 2 ≤ qBinomCoeff 6 3 3 ∧
    qBinomCoeff 6 3 7 ≤ qBinomCoeff 6 3 6 ∧
    qBinomCoeff 6 3 2 ≤ qBinomCoeff 6 3 4 ∧
    qBinomCoeff 3 5 0 = 0 := by
  have hu2 := sylvester_stanley_qBinomCoeff_unimodal 6 3 2
  have hu6 := sylvester_stanley_qBinomCoeff_unimodal 6 3 6
  refine ⟨by decide, ⟨⟨![2, 1, 1], ?_, ?_, by decide⟩⟩,
    (hu2.left (by decide)).left, (hu2.left (by decide)).right,
    hu2.right.left (by decide) (by decide),
    hu2.right.right.left (by decide),
    hu6.right.right.right.left (by decide),
    hu2.right.right.right.right,
    by decide⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · intro i; fin_cases i <;> decide

/-! ### 5. Zero-axiom `#print axioms` guard -/

/--
info: 'Cslib.Algebra.LieAndSl2.qBinomCoeff' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Algebra.LieAndSl2.qBinomCoeff

end Cslib.Algebra.LieAndSl2.Tests
