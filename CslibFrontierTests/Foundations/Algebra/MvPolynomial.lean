/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Algebra.MvPolynomial.FewnomialCircuitsAndTrinomials
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import CslibFrontier.Foundations.Algebra.MvPolynomial.WarrenAndZeroPatterns
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Rat.Init
import Mathlib.Tactic.Linarith

/-!
# Multivariate polynomial fewnomial, trinomial, and Warren zero-pattern tests

Consolidated tests and axiom audits for fewnomial circuits, trinomials, and Warren zero-pattern
bounds.
-/

set_option linter.privateModule false

/-! ## Tests for `CslibFrontier.Foundations.Algebra.MvPolynomial.FewnomialCircuitsAndTrinomials` -/
namespace CslibFrontierTests.Foundations.Algebra.MvPolynomial.FewnomialCircuitsAndTrinomials

open _root_.MvPolynomial Cslib.ForMathlib.MvPolynomial Finset
open scoped BigOperators

/-- Concrete non-vacuous `n = 1` Gale logarithmic master-function witness
`-log 4 + 2 log(1 + t) - log(1/4 + t)`, attaining exact equality `Z.ncard = 2` at `{0, 2}`. -/
example :
    let a : Fin 2 → ℝ := ![1, 1]
    let b : Fin 2 → ℝ := ![1, 1 / 4]
    let w : Fin 2 → ℝ := ![2, -1]
    let c : ℝ := -Real.log 4
    let Z := {t : ℝ | (∀ j, 0 < b j + a j * t) ∧
      c + ∑ j : Fin 2, w j * Real.log (b j + a j * t) = 0}
    Z.Finite ∧ Z.ncard = 2 := by
  intro a b w c Z
  have hstat : ∃ t₀ : ℝ, (∀ j, 0 < b j + a j * t₀) ∧
      ∑ j : Fin 2, w j * a j / (b j + a j * t₀) ≠ 0 := by
    refine ⟨0, fun j => by fin_cases j <;> norm_num [a, b], ?_⟩
    rw [Fin.sum_univ_two]
    norm_num [a, b, w]
  rcases ncard_zeros_galeLogMaster_le a b w c hstat with ⟨hfin, hle⟩
  have h0 : (0 : ℝ) ∈ Z := by
    refine ⟨fun j => by fin_cases j <;> norm_num [a, b], ?_⟩
    rw [Fin.sum_univ_two]
    simp only [a, b, w, c, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, add_zero, Real.log_one, one_div, Real.log_inv]
    ring
  have h2 : (2 : ℝ) ∈ Z := by
    refine ⟨fun j => by fin_cases j <;> norm_num [a, b], ?_⟩
    rw [Fin.sum_univ_two]
    simp only [a, b, w, c, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : (1 : ℝ) + 1 * 2 = 3 := by norm_num
    have h2' : (1 / 4 : ℝ) + 1 * 2 = 3 ^ 2 / 4 := by norm_num
    rw [h1, h2', Real.log_div (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  have hsub : ({0, 2} : Set ℝ) ⊆ Z := by
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨h0, h2⟩
  have hge : 2 ≤ Z.ncard := by
    have hp : ({0, 2} : Set ℝ).ncard = 2 := Set.ncard_pair (by norm_num)
    exact hp ▸ Set.ncard_le_ncard hsub hfin
  exact ⟨hfin, le_antisymm hle hge⟩

/-- Concrete non-vacuous `n = 1` fewnomial simplex witness `x₀ - 2 = 0`, attaining `Z.ncard = 1` at
`![2]`. -/
example :
    let Cmat : Fin 1 → Fin 2 → ℝ := ![![1, -2]]
    let α : Fin 2 → Fin 1 → ℝ := ![![1], ![0]]
    let Z := {x : Fin 1 → ℝ | (∀ r, 0 < x r) ∧
      (∀ i, ∑ j : Fin 2, Cmat i j * ∏ r : Fin 1, (x r) ^ (α j r) = 0) ∧
      (fewnomialJacMatrix Cmat α x).det ≠ 0}
    Z.Finite ∧ Z.ncard = 1 := by
  intro Cmat α Z
  rcases ncard_nondegPosZeros_fewnomialSimplex_le le_rfl Cmat α with ⟨hfin, hle⟩
  have hmem : (![2] : Fin 1 → ℝ) ∈ Z := by
    refine ⟨fun r => by fin_cases r; norm_num, fun i => ?_, ?_⟩
    · fin_cases i
      simp [Cmat, α, Fin.sum_univ_two]
    · simp [fewnomialJacMatrix, Cmat, α, Fin.sum_univ_two]
  have hge : 1 ≤ Z.ncard := by
    have hs : ({(![2] : Fin 1 → ℝ)} : Set (Fin 1 → ℝ)).ncard = 1 := Set.ncard_singleton _
    exact hs.symm.le.trans (Set.ncard_le_ncard (Set.singleton_subset_iff.mpr hmem) hfin)
  exact ⟨hfin, le_antisymm hle hge⟩

/-- Concrete non-vacuous `n = 1` real-exponent and `MvPolynomial` circuit witnesses on
`X₀^2 - 3 X₀ + 2`, attaining `Z.ncard = 2` at `{![1], ![2]}`, plus `n = 3` attainment check. -/
example :
    let Cmat : Fin 1 → Fin 3 → ℝ := ![![1, -3, 2]]
    let α : Fin 3 → Fin 1 → ℝ := ![![2], ![1], ![0]]
    let P : Fin 1 → MvPolynomial (Fin 1) ℝ := ![X 0 ^ 2 - C 3 * X 0 + C 2]
    let Zf := {x : Fin 1 → ℝ | (∀ r, 0 < x r) ∧
      (∀ i, ∑ j : Fin 3, Cmat i j * ∏ r : Fin 1, (x r) ^ (α j r) = 0) ∧
      (fewnomialJacMatrix Cmat α x).det ≠ 0}
    let Zp := {x : Fin 1 → ℝ | (∀ r, 0 < x r) ∧ (∀ i, eval x (P i) = 0) ∧
      ((jacobianMatrix P).map (eval x)).det ≠ 0}
    Zf.ncard = 2 ∧ Zp.ncard = 2 ∧
    ∃ (P₃ : Fin 3 → MvPolynomial (Fin 3) ℝ) (S₃ : Finset (Fin 3 →₀ ℕ)),
      S₃.card = 5 ∧
      {x : Fin 3 → ℝ | (∀ r, 0 < x r) ∧ (∀ i, eval x (P₃ i) = 0) ∧
        ((jacobianMatrix P₃).map (eval x)).det ≠ 0}.ncard = 4 := by
  intro Cmat α P Zf Zp
  let S : Finset (Fin 1 →₀ ℕ) := {0, Finsupp.single 0 1, Finsupp.single 0 2}
  rcases ncard_nondegPosZeros_fewnomialCircuit_le le_rfl Cmat α with ⟨hZf_fin, hZf_le⟩
  have hsupp : ∀ i, (P i).support ⊆ S := by
    intro i m hm
    fin_cases i
    simp only [P, Matrix.cons_val_fin_one, mem_support_iff] at hm
    by_contra h
    simp only [S, mem_insert, mem_singleton, not_or] at h
    exact hm (by simp [coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, h.1, h.2.1, h.2.2])
  have hScard : S.card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
  rcases ncard_nondegPosZeros_mvPolyCircuit_le le_rfl P S hsupp hScard with ⟨hZp_fin, hZp_le⟩
  have hne12 : (![1] : Fin 1 → ℝ) ≠ ![2] := fun h => by
    have h0 := congr_fun h 0
    norm_num at h0
  have hf1 : (![1] : Fin 1 → ℝ) ∈ Zf := by
    refine ⟨fun r => by fin_cases r; norm_num, fun i => ?_, ?_⟩
    · fin_cases i
      simp [Cmat, α, Fin.sum_univ_three]
      norm_num
    · simp [fewnomialJacMatrix, Cmat, α, Fin.sum_univ_three]
      norm_num
  have hf2 : (![2] : Fin 1 → ℝ) ∈ Zf := by
    refine ⟨fun r => by fin_cases r; norm_num, fun i => ?_, ?_⟩
    · fin_cases i
      simp [Cmat, α, Fin.sum_univ_three]
      norm_num
    · simp [fewnomialJacMatrix, Cmat, α, Fin.sum_univ_three]
      norm_num
  have hp1 : (![1] : Fin 1 → ℝ) ∈ Zp := by
    refine ⟨fun r => by fin_cases r; norm_num, fun i => by fin_cases i; simp [P]; norm_num, ?_⟩
    simp [Matrix.map_apply, jacobianMatrix, P, sq, pderiv_X]
    norm_num
  have hp2 : (![2] : Fin 1 → ℝ) ∈ Zp := by
    refine ⟨fun r => by fin_cases r; norm_num, fun i => by fin_cases i; simp [P]; norm_num, ?_⟩
    simp [Matrix.map_apply, jacobianMatrix, P, sq, pderiv_X]
    norm_num
  have hpair : ({(![1] : Fin 1 → ℝ), ![2]} : Set (Fin 1 → ℝ)).ncard = 2 := Set.ncard_pair hne12
  have hZf_ge : 2 ≤ Zf.ncard := by
    refine hpair ▸ Set.ncard_le_ncard ?_ hZf_fin
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hf1, hf2⟩
  have hZp_ge : 2 ≤ Zp.ncard := by
    refine hpair ▸ Set.ncard_le_ncard ?_ hZp_fin
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hp1, hp2⟩
  obtain ⟨P₃, S₃, _, hS₃, _, hZ₃, _⟩ := exists_mvPolyCircuit_nondegPosZeros_eq 3 (by omega)
  exact ⟨le_antisymm hZf_le hZf_ge, le_antisymm hZp_le hZp_ge, P₃, S₃, hS₃, hZ₃⟩

/-- Concrete non-vacuous Beta trinomial, bivariate real-exponent trinomial, DRRS `= 5`, and
`n = 4, 5` Kushnirenko refutation checks (`25 > 16`, `50 > 32`). -/
example :
    let c : Fin 3 → ℝ := ![1, -1, 3 / 16]
    let a : Fin 3 → ℝ := ![2, 1, 0]
    let b : Fin 3 → ℝ := ![0, 0, 0]
    let Zb := {w : ℝ | 0 < w ∧ w < 1 ∧ ∑ i : Fin 3, c i * w ^ (a i) * (1 - w) ^ (b i) = 0}
    let c₀ : Fin 3 → ℝ := ![1, -2, 0]
    let a₀ : Fin 3 → ℝ := ![1, 0, 0]
    let b₀ : Fin 3 → ℝ := ![0, 0, 0]
    let c₁ : Fin 3 → ℝ := ![1, -3, 2]
    let a₁ : Fin 3 → ℝ := ![0, 0, 0]
    let b₁ : Fin 3 → ℝ := ![2, 1, 0]
    let f₀ := fun x : Fin 2 → ℝ => ∑ j : Fin 3, c₀ j * (x 0) ^ (a₀ j) * (x 1) ^ (b₀ j)
    let f₁ := fun x : Fin 2 → ℝ => ∑ j : Fin 3, c₁ j * (x 0) ^ (a₁ j) * (x 1) ^ (b₁ j)
    let detJ := fun x : Fin 2 → ℝ =>
      (∑ j, c₀ j * a₀ j * (x 0)⁻¹ * (x 0) ^ (a₀ j) * (x 1) ^ (b₀ j)) *
        (∑ j, c₁ j * b₁ j * (x 1)⁻¹ * (x 0) ^ (a₁ j) * (x 1) ^ (b₁ j)) -
      (∑ j, c₀ j * b₀ j * (x 1)⁻¹ * (x 0) ^ (a₀ j) * (x 1) ^ (b₀ j)) *
        (∑ j, c₁ j * a₁ j * (x 0)⁻¹ * (x 0) ^ (a₁ j) * (x 1) ^ (b₁ j))
    let Zt := {x : Fin 2 → ℝ | 0 < x 0 ∧ 0 < x 1 ∧ f₀ x = 0 ∧ f₁ x = 0 ∧ detJ x ≠ 0}
    eval (![1, 1] : Fin 2 → ℝ) (drrsTrinomialSys 0) = 44 / 31 ∧
    2 ≤ Zb.ncard ∧ Zb.ncard ≤ 5 ∧
    2 ≤ Zt.ncard ∧ Zt.ncard ≤ 5 ∧
    {x : Fin 2 → ℝ | (∀ r, 0 < x r) ∧ (∀ i, eval x (drrsTrinomialSys i) = 0) ∧
      ((jacobianMatrix drrsTrinomialSys).map (eval x)).det ≠ 0}.ncard = 5 ∧
    (∃ P₄ : Fin 4 → MvPolynomial (Fin 4) ℝ, (∀ i, (P₄ i).support.card ≤ 3) ∧
      {x : Fin 4 → ℝ | (∀ r, 0 < x r) ∧ (∀ i, eval x (P₄ i) = 0) ∧
        ((jacobianMatrix P₄).map (eval x)).det ≠ 0}.ncard = 25) ∧
    (∃ P₅ : Fin 5 → MvPolynomial (Fin 5) ℝ, (∀ i, (P₅ i).support.card ≤ 3) ∧
      {x : Fin 5 → ℝ | (∀ r, 0 < x r) ∧ (∀ i, eval x (P₅ i) = 0) ∧
        ((jacobianMatrix P₅).map (eval x)).det ≠ 0}.ncard = 50) := by
  intro c a b Zb c₀ a₀ b₀ c₁ a₁ b₁ f₀ f₁ detJ Zt
  have hne : ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < 1 ∧
      ∑ i : Fin 3, c i * w₀ ^ (a i) * (1 - w₀) ^ (b i) ≠ 0 := by
    refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    rw [Fin.sum_univ_three]
    simp only [c, a, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Real.rpow_zero, Real.rpow_one, Real.rpow_two]
    norm_num
  rcases ncard_zeros_betaTrinomial_le c a b hne with ⟨hZb_fin, hZb_le⟩
  have hb1 : (1 / 4 : ℝ) ∈ Zb := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    rw [Fin.sum_univ_three]
    simp only [c, a, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Real.rpow_zero, Real.rpow_one, Real.rpow_two]
    norm_num
  have hb2 : (3 / 4 : ℝ) ∈ Zb := by
    refine ⟨by norm_num, by norm_num, ?_⟩
    rw [Fin.sum_univ_three]
    simp only [c, a, b, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Real.rpow_zero, Real.rpow_one, Real.rpow_two]
    norm_num
  have hZb_ge : 2 ≤ Zb.ncard := by
    have hp : ({(1 / 4 : ℝ), 3 / 4} : Set ℝ).ncard = 2 := Set.ncard_pair (by norm_num)
    refine hp ▸ Set.ncard_le_ncard ?_ hZb_fin
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hb1, hb2⟩
  rcases ncard_nondegPosZeros_bivariateTrinomials_le c₀ a₀ b₀ c₁ a₁ b₁ with ⟨hZt_fin, hZt_le⟩
  have ht1 : (![2, 1] : Fin 2 → ℝ) ∈ Zt := by
    refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩ <;>
    · simp only [f₀, f₁, detJ, c₀, a₀, b₀, c₁, a₁, b₁, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Real.rpow_zero, Real.rpow_one, Real.rpow_two]
      norm_num
  have ht2 : (![2, 2] : Fin 2 → ℝ) ∈ Zt := by
    refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩ <;>
    · simp only [f₀, f₁, detJ, c₀, a₀, b₀, c₁, a₁, b₁, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Real.rpow_zero, Real.rpow_one, Real.rpow_two]
      norm_num
  have hne_t : (![2, 1] : Fin 2 → ℝ) ≠ ![2, 2] := fun h => by
    have h1 := congr_fun h 1
    norm_num at h1
  have hZt_ge : 2 ≤ Zt.ncard := by
    have hp : ({(![2, 1] : Fin 2 → ℝ), ![2, 2]} : Set (Fin 2 → ℝ)).ncard = 2 :=
      Set.ncard_pair hne_t
    refine hp.symm.le.trans (Set.ncard_le_ncard ?_ hZt_fin)
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨ht1, ht2⟩
  rcases drrsTrinomialSys_nondegPosZeros_eq_five with ⟨_, _, hdrrs5⟩
  obtain ⟨P₄, hP₄s, _, _, hP₄c⟩ := exists_mvPolyTrinomialSys_nondegPosZeros_eq 4 (by omega)
  obtain ⟨P₅, hP₅s, _, _, hP₅c⟩ := exists_mvPolyTrinomialSys_nondegPosZeros_eq 5 (by omega)
  refine ⟨by simp [drrsTrinomialSys], hZb_ge, hZb_le, hZt_ge, hZt_le, hdrrs5,
    ⟨P₄, hP₄s, by simpa using hP₄c⟩, ⟨P₅, hP₅s, by simpa using hP₅c⟩⟩

/--
info: 'Cslib.ForMathlib.MvPolynomial.ncard_zeros_galeLogMaster_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.ForMathlib.MvPolynomial.ncard_zeros_galeLogMaster_le

/--
info: 'Cslib.ForMathlib.MvPolynomial.ncard_nondegPosZeros_fewnomialSimplex_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.ForMathlib.MvPolynomial.ncard_nondegPosZeros_fewnomialSimplex_le

/--
info: 'Cslib.ForMathlib.MvPolynomial.ncard_nondegPosZeros_fewnomialCircuit_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.ForMathlib.MvPolynomial.ncard_nondegPosZeros_fewnomialCircuit_le

/--
info: 'Cslib.ForMathlib.MvPolynomial.ncard_nondegPosZeros_mvPolyCircuit_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.ForMathlib.MvPolynomial.ncard_nondegPosZeros_mvPolyCircuit_le

/--
info: 'Cslib.ForMathlib.MvPolynomial.exists_mvPolyCircuit_nondegPosZeros_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.ForMathlib.MvPolynomial.exists_mvPolyCircuit_nondegPosZeros_eq

/--
info: 'Cslib.ForMathlib.MvPolynomial.ncard_zeros_betaTrinomial_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.ForMathlib.MvPolynomial.ncard_zeros_betaTrinomial_le

/--
info: 'Cslib.ForMathlib.MvPolynomial.ncard_nondegPosZeros_bivariateTrinomials_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.ForMathlib.MvPolynomial.ncard_nondegPosZeros_bivariateTrinomials_le

/--
info: 'Cslib.ForMathlib.MvPolynomial.drrsTrinomialSys_nondegPosZeros_eq_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.ForMathlib.MvPolynomial.drrsTrinomialSys_nondegPosZeros_eq_five

/--
info: 'Cslib.ForMathlib.MvPolynomial.exists_mvPolyTrinomialSys_nondegPosZeros_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.ForMathlib.MvPolynomial.exists_mvPolyTrinomialSys_nondegPosZeros_eq

end CslibFrontierTests.Foundations.Algebra.MvPolynomial.FewnomialCircuitsAndTrinomials

/-! ## Tests for `CslibFrontier.Foundations.Algebra.MvPolynomial.WarrenAndZeroPatterns` -/
namespace CslibFrontierTests.Foundations.Algebra.MvPolynomial.WarrenAndZeroPatterns

open Finset _root_.MvPolynomial Cslib.ForMathlib.MvPolynomial
open scoped BigOperators

/-- Tight instantiation of `Cslib.ForMathlib.MvPolynomial.card_commonZeros_diagMonic_le` over `ℚ`
at `n = 1, D = 2` for `X 0 ^ 2 - 1` with the two roots `±1`. -/
example :
    #({(fun _ : Fin 1 => (1 : ℚ)), (fun _ : Fin 1 => (-1 : ℚ))} : Finset (Fin 1 → ℚ)) ≤ 2 ^ 1 := by
  refine card_commonZeros_diagMonic_le (K := ℚ) (n := 1) (D := 2) (by decide)
    (fun _ => C (1 : ℚ)) (fun _ => by simp) _ ?_
  intro z hz j
  fin_cases j
  rcases Finset.mem_insert.mp hz with rfl | hz'
  · simp
  · rcases Finset.mem_singleton.mp hz' with rfl
    simp

/-- Tight instantiation of `Cslib.ForMathlib.MvPolynomial.card_zeroPatterns_mvPoly_le` over the
integral domain `ℤ` at `n = 1, m = 2, d = 1` for `P = ![X 0, X 0 - 1]` with the three realized
zero-patterns `∅`, `{0}`, and `{1}`. -/
example :
    #({(∅ : Finset (Fin 2)), ({0} : Finset (Fin 2)), ({1} : Finset (Fin 2))} :
        Finset (Finset (Fin 2))) ≤ (1 + 2 * 1).choose 1 := by
  let P : Fin 2 → MvPolynomial (Fin 1) ℤ := ![X 0, X 0 - C 1]
  have hd : ∀ i : Fin 2, (P i).totalDegree ≤ 1 := by
    intro i
    fin_cases i
    · simp [P, totalDegree_X]
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
      simp [totalDegree_X]
  refine card_zeroPatterns_mvPoly_le (K := ℤ) (n := 1) (m := 2) (d := 1) P hd _ ?_
  intro S hS
  rcases Finset.mem_insert.mp hS with rfl | hS1
  · refine ⟨fun _ => 2, fun i => ?_⟩
    fin_cases i <;> simp [P]
  · rcases Finset.mem_insert.mp hS1 with rfl | hS2
    · refine ⟨fun _ => 0, fun i => ?_⟩
      fin_cases i <;> simp [P]
    · rcases Finset.mem_singleton.mp hS2 with rfl
      refine ⟨fun _ => 1, fun i => ?_⟩
      fin_cases i <;> simp [P]

/-- Concrete instantiation of `Cslib.ForMathlib.MvPolynomial.card_components_mvPolyZero_le` on
the two-point real variety `V(X 0 ^ 2 - 1) ⊆ ℝ¹` (`n = 1, d = 2, k = 1`). -/
example :
    #({(fun _ : Fin 1 => (-1 : ℝ)), (fun _ : Fin 1 => (1 : ℝ))} : Finset (Fin 1 → ℝ)) ≤
      (2 * 2 + 1) ^ 1 := by
  let h : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ => X 0 ^ 2 - C 1
  have hd : ∀ r : Fin 1, (h r).totalDegree ≤ 2 := by
    intro r
    refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
    simp [totalDegree_X_pow]
  refine card_components_mvPolyZero_le h hd _ ?_ ?_
  · intro a ha r
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · simp [h]
    · rcases Finset.mem_singleton.mp ha' with rfl
      simp [h]
  · intro a ha b hb hab hconn
    have hpc : IsPreconnected (connectedComponentIn {x : Fin 1 → ℝ | ∀ r, eval x (h r) = 0} a) :=
      isPreconnected_connectedComponentIn
    let Oneg : Set (Fin 1 → ℝ) := {x | x 0 < 0}
    let Opos : Set (Fin 1 → ℝ) := {x | 0 < x 0}
    have hOneg : IsOpen Oneg := isOpen_lt (continuous_apply 0) continuous_const
    have hOpos : IsOpen Opos := isOpen_lt continuous_const (continuous_apply 0)
    have hcov : connectedComponentIn {x : Fin 1 → ℝ | ∀ r, eval x (h r) = 0} a ⊆ Oneg ∪ Opos := by
      intro x hx
      have hxV := connectedComponentIn_subset _ _ hx (0 : Fin 1)
      simp only [h, map_sub, map_pow, eval_X, eval_C] at hxV
      have hne : x 0 ≠ 0 := by intro h0; rw [h0] at hxV; norm_num at hxV
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl hlt
      · exact Or.inr hgt
    have haV : a ∈ {x : Fin 1 → ℝ | ∀ r, eval x (h r) = 0} := by
      intro r
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · simp [h]
      · rcases Finset.mem_singleton.mp ha' with rfl; simp [h]
    have ha_mem := mem_connectedComponentIn haV
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact hab rfl
      · rcases Finset.mem_singleton.mp hb' with rfl
        obtain ⟨z, _, hz1, hz2⟩ :=
          hpc Oneg Opos hOneg hOpos hcov ⟨_, ha_mem, by norm_num [Oneg]⟩
            ⟨_, hconn, by norm_num [Opos]⟩
        have hz1' : z 0 < 0 := hz1
        have hz2' : 0 < z 0 := hz2
        linarith
    · rcases Finset.mem_singleton.mp ha' with rfl
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · obtain ⟨z, _, hz1, hz2⟩ :=
          hpc Oneg Opos hOneg hOpos hcov ⟨_, hconn, by norm_num [Oneg]⟩
            ⟨_, ha_mem, by norm_num [Opos]⟩
        have hz1' : z 0 < 0 := hz1
        have hz2' : 0 < z 0 := hz2
        linarith
      · rcases Finset.mem_singleton.mp hb' with rfl
        exact hab rfl

/-- Concrete instantiations of `Cslib.ForMathlib.MvPolynomial.card_strictSignPatterns_mvPoly_le`
(`d = 1`) and `Cslib.ForMathlib.MvPolynomial.card_strictSignPatterns_mvPoly_closed_le` (`d = 2`)
for `P = ![X 0, X 0 - 1]` over `ℝ` at `n = 1, m = 2` with the three strict sign patterns
`![false, false]`, `![true, false]`, and `![true, true]`. -/
example :
    let 𝒮 : Finset (Fin 2 → Bool) := {![false, false], ![true, false], ![true, true]}
    #𝒮 ≤ 1 + 2 * (2 * max 1 2 + 1) ^ 1 * ∑ k ∈ Icc 1 (min 1 2), 2 ^ k * Nat.choose 2 k ∧
    (#𝒮 : ℝ) ≤ 2 * (2 * Real.exp 1 * ((2 * 2 + 1 : ℕ) : ℝ) * (2 : ℝ) / (1 : ℝ)) ^ 1 := by
  let P : Fin 2 → MvPolynomial (Fin 1) ℝ := ![X 0, X 0 - C 1]
  have hd1 : ∀ i : Fin 2, (P i).totalDegree ≤ 1 := by
    intro i
    fin_cases i
    · simp [P, totalDegree_X]
    · refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
      simp [totalDegree_X]
  have hrealized : ∀ σ ∈ ({![false, false], ![true, false], ![true, true]} :
        Finset (Fin 2 → Bool)),
      ∃ x : Fin 1 → ℝ, ∀ i : Fin 2, eval x (P i) ≠ 0 ∧ (σ i = true ↔ 0 < eval x (P i)) := by
    intro σ hσ
    rcases Finset.mem_insert.mp hσ with rfl | hσ1
    · refine ⟨fun _ => -1, fun i => ?_⟩
      fin_cases i
      · simp [P]
      · simp [P]; norm_num
    · rcases Finset.mem_insert.mp hσ1 with rfl | hσ2
      · refine ⟨fun _ => (1 / 2 : ℝ), fun i => ?_⟩
        fin_cases i
        · simp [P]
        · simp [P]; norm_num
      · rcases Finset.mem_singleton.mp hσ2 with rfl
        refine ⟨fun _ => 2, fun i => ?_⟩
        fin_cases i
        · simp [P]
        · simp [P]; norm_num
  refine ⟨card_strictSignPatterns_mvPoly_le P hd1 _ hrealized,
    ?_⟩
  simpa using card_strictSignPatterns_mvPoly_closed_le (d := 2) (by decide) (by decide) (by decide)
    P (fun i => (hd1 i).trans (by decide)) _ hrealized

/-- Non-triviality instantiations strictly beating the trivial `2 ^ m` Bool-assignment bound:
at `n = 1, m = 8, d = 1`, `Cslib.ForMathlib.MvPolynomial.card_strictSignPatterns_mvPoly_le` bounds
`#(𝒮 8) = 9` realized strict sign patterns by `161 < 2 ^ 8`; at `n = 1, m = 9, d = 2`,
`Cslib.ForMathlib.MvPolynomial.card_strictSignPatterns_mvPoly_closed_le` bounds `#(𝒮 9) = 10`
realized strict sign patterns by `180 * exp 1 < 2 ^ 9`. -/
example :
    let pat (m : ℕ) (t : Fin (m + 1)) (i : Fin m) : Bool := decide (i.val < t.val)
    let 𝒮 (m : ℕ) : Finset (Fin m → Bool) := Finset.univ.image (pat m)
    let B₈ : ℕ := 1 + 2 * (2 * max 1 2 + 1) ^ 1 * ∑ k ∈ Icc 1 (min 1 8), 2 ^ k * Nat.choose 8 k
    let B₉ : ℝ := 2 * (2 * Real.exp 1 * ((2 * 2 + 1 : ℕ) : ℝ) * ((9 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) ^ 1
    #(𝒮 8) = 9 ∧ #(𝒮 8) ≤ B₈ ∧ B₈ < 2 ^ 8 ∧
    #(𝒮 9) = 10 ∧ (#(𝒮 9) : ℝ) ≤ B₉ ∧ B₉ < (2 : ℝ) ^ 9 := by
  intro pat 𝒮 B₈ B₉
  let P (m : ℕ) (i : Fin m) : MvPolynomial (Fin 1) ℝ := X 0 - C (i.val : ℝ)
  have hd1 (m : ℕ) (i : Fin m) : (P m i).totalDegree ≤ 1 := by
    refine (totalDegree_sub _ _).trans (max_le ?_ ((totalDegree_C _).trans_le (Nat.zero_le 1)))
    simp [totalDegree_X]
  have hpat_inj (m : ℕ) : Function.Injective (pat m) := by
    intro t₁ t₂ hEq
    ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hi : t₁.val < m := by omega
      have h := congrFun hEq ⟨t₁.val, hi⟩
      simp [pat, hlt] at h
    · have hi : t₂.val < m := by omega
      have h := congrFun hEq ⟨t₂.val, hi⟩
      simp [pat, hgt] at h
  have hcard (m : ℕ) : #(𝒮 m) = m + 1 := by
    dsimp only [𝒮]
    rw [Finset.card_image_of_injective _ (hpat_inj m), Finset.card_univ, Fintype.card_fin]
  have hrealized (m : ℕ) : ∀ σ ∈ 𝒮 m, ∃ x : Fin 1 → ℝ, ∀ i : Fin m,
      eval x (P m i) ≠ 0 ∧ (σ i = true ↔ 0 < eval x (P m i)) := by
    intro σ hσ
    rcases Finset.mem_image.mp hσ with ⟨t, _, rfl⟩
    refine ⟨fun _ => (t.val : ℝ) - 1 / 2, fun i => ?_⟩
    have hev : eval (fun _ : Fin 1 => (t.val : ℝ) - 1 / 2) (P m i) =
        (t.val : ℝ) - 1 / 2 - (i.val : ℝ) := by
      simp [P]
    rw [hev]
    refine ⟨?_, ?_⟩
    · intro h0
      have h2 : ((2 * t.val : ℕ) : ℝ) = ((2 * i.val + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      have hnat : 2 * t.val = 2 * i.val + 1 := Nat.cast_inj.mp h2
      omega
    · simp only [pat, decide_eq_true_eq]
      constructor
      · intro hlt
        have hle : (i.val : ℝ) + 1 ≤ (t.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith
      · intro hpos
        by_contra hge
        have hle : (t.val : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast Nat.le_of_not_lt hge
        linarith
  refine ⟨hcard 8,
    card_strictSignPatterns_mvPoly_le (P 8) (hd1 8) (𝒮 8) (hrealized 8),
    by decide, hcard 9, ?_, ?_⟩
  · exact card_strictSignPatterns_mvPoly_closed_le (d := 2) (by decide) (by decide) (by decide)
      (P 9) (fun i => (hd1 9 i).trans (by decide)) (𝒮 9) (hrealized 9)
  · dsimp only [B₉]
    push_cast
    linarith [Real.exp_one_lt_d9]

/-- Boundary instantiations of `Cslib.ForMathlib.MvPolynomial.card_strictSignPatterns_mvPoly_le`
at `n = 0`, `m = 0`, and `d = 0`, checking the sharp `= 1` upper bound at `n = 0` and `m = 0`. -/
example :
    let B₀ : ℕ := 1 + 2 * (2 * max 0 2 + 1) ^ 0 * ∑ k ∈ Icc 1 (min 0 2), 2 ^ k * Nat.choose 2 k
    let Bₘ : ℕ := 1 + 2 * (2 * max 0 2 + 1) ^ 1 * ∑ k ∈ Icc 1 (min 1 0), 2 ^ k * Nat.choose 0 k
    B₀ = 1 ∧ #({![true, false]} : Finset (Fin 2 → Bool)) ≤ B₀ ∧
    Bₘ = 1 ∧ #({Fin.elim0} : Finset (Fin 0 → Bool)) ≤ Bₘ ∧
    #({![true]} : Finset (Fin 1 → Bool)) ≤
      1 + 2 * (2 * max 0 2 + 1) ^ 1 * ∑ k ∈ Icc 1 (min 1 1), 2 ^ k * Nat.choose 1 k := by
  refine ⟨by decide, ?_, by decide, ?_, ?_⟩
  · refine card_strictSignPatterns_mvPoly_le (n := 0) (m := 2) (d := 0)
      ![C (1 : ℝ), C (-1 : ℝ)] (fun i => by fin_cases i <;> simp) _ ?_
    intro σ hσ
    rcases Finset.mem_singleton.mp hσ with rfl
    refine ⟨Fin.elim0, fun i => ?_⟩
    fin_cases i <;> norm_num
  · refine card_strictSignPatterns_mvPoly_le (n := 1) (m := 0) (d := 0)
      Fin.elim0 (fun i => Fin.elim0 i) _ ?_
    intro σ _
    exact ⟨fun _ => 0, fun i => Fin.elim0 i⟩
  · refine card_strictSignPatterns_mvPoly_le (n := 1) (m := 1) (d := 0)
      ![C (1 : ℝ)] (fun i => by fin_cases i; simp) _ ?_
    intro σ hσ
    rcases Finset.mem_singleton.mp hσ with rfl
    refine ⟨fun _ => 0, fun i => ?_⟩
    fin_cases i
    norm_num

end CslibFrontierTests.Foundations.Algebra.MvPolynomial.WarrenAndZeroPatterns
