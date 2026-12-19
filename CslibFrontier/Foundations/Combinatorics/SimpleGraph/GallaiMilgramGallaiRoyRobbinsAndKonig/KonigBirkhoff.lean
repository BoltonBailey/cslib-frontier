/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.PEquiv
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Hall.Basic

/-!
# Kőnig–Frobenius–Birkhoff Regular `ℕ`-Matrix Decomposition

Proves the exact decomposition (`konig_birkhoff_permNatMatrix_sum_iff`) of `k`-regular square
`ℕ`-matrices into sums of `k` permutation matrices via Hall's marriage theorem, without `Real` or
`Complex`.

## Main results

* `Cslib.Combinatorics.GallaiMilgramRobbins.konig_birkhoff_permNatMatrix_sum_iff`
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.GallaiMilgramRobbins

open scoped BigOperators

private theorem perm_toMatrix_apply {n : ℕ} (τ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (τ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℕ) i j = if τ i = j then 1 else 0 := by
  simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq,
    eq_comm]

private theorem sum_perm_toMatrix_row {n : ℕ} (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    ∑ j : Fin n, (τ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℕ) i j = 1 := by
  simp only [perm_toMatrix_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem sum_perm_toMatrix_col {n : ℕ} (τ : Equiv.Perm (Fin n)) (j : Fin n) :
    ∑ i : Fin n, (τ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℕ) i j = 1 := by
  have hiff : ∀ i : Fin n, τ i = j ↔ i = τ⁻¹ j := fun i => (Equiv.eq_symm_apply τ).symm
  simp only [perm_toMatrix_apply, hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Kőnig–Frobenius–Birkhoff exact `k`-regular `ℕ`-matrix decomposition (`iff`):** a square
`ℕ`-matrix is a sum of `k` permutation matrices `(σ r).toPEquiv.toMatrix` iff every row and column
sum equals `k`. -/
theorem konig_birkhoff_permNatMatrix_sum_iff {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) :
    (∃ σ : Fin k → Equiv.Perm (Fin n),
        M = ∑ r : Fin k, ((σ r).toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℕ)) ↔
      (∀ i : Fin n, ∑ j : Fin n, M i j = k) ∧ ∀ j : Fin n, ∑ i : Fin n, M i j = k := by
  constructor
  · rintro ⟨σ, rfl⟩
    refine ⟨fun i => ?_, fun j => ?_⟩
    · simp only [Matrix.sum_apply]
      rw [Finset.sum_comm]
      simp only [sum_perm_toMatrix_row, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
    · simp only [Matrix.sum_apply]
      rw [Finset.sum_comm]
      simp only [sum_perm_toMatrix_col, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
  · induction k generalizing M with
    | zero =>
      rintro ⟨hrow, _⟩
      refine ⟨Fin.elim0, ?_⟩
      ext i j
      have := Finset.single_le_sum (f := fun j' => M i j')
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have := hrow i
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Matrix.zero_apply]
      omega
    | succ k ih =>
      rintro ⟨hrow, hcol⟩
      let R (i : Fin n) : Finset (Fin n) := Finset.univ.filter fun j => 1 ≤ M i j
      have hhall (s : Finset (Fin n)) : s.card ≤ (s.biUnion R).card := by
        refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos k)
        calc (k + 1) * s.card = ∑ i ∈ s, ∑ j : Fin n, M i j := by
              simp_rw [hrow, Finset.sum_const, smul_eq_mul, mul_comm]
          _ = ∑ i ∈ s, ∑ j ∈ s.biUnion R, M i j := Finset.sum_congr rfl fun i hi =>
              (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by_contra fun hne =>
                hj (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr
                  ⟨Finset.mem_univ j, by omega⟩⟩)).symm
          _ = ∑ j ∈ s.biUnion R, ∑ i ∈ s, M i j := Finset.sum_comm
          _ ≤ (k + 1) * (s.biUnion R).card := (Finset.sum_le_sum fun j _ =>
              (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans_eq (hcol j)).trans_eq
              (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
      obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective R).mp hhall
      let σ₀ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
      let M' : Matrix (Fin n) (Fin n) ℕ :=
        Matrix.of fun i j => M i j - (σ₀.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℕ) i j
      have hM_eq : M = (σ₀.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℕ) + M' := by
        ext i j
        simp only [M', Matrix.add_apply, Matrix.of_apply, perm_toMatrix_apply]
        by_cases h : σ₀ i = j
        · have : 1 ≤ M i (σ₀ i) := (Finset.mem_filter.mp (hfmem i)).right
          subst h
          simp only [↓reduceIte]
          omega
        · simp only [h, ↓reduceIte, Nat.sub_zero, zero_add]
      rcases ih M' ⟨fun i => by
          have h1 := hM_eq ▸ hrow i
          simp only [Matrix.add_apply, Finset.sum_add_distrib, sum_perm_toMatrix_row] at h1
          omega,
        fun j => by
          have h1 := hM_eq ▸ hcol j
          simp only [Matrix.add_apply, Finset.sum_add_distrib, sum_perm_toMatrix_col] at h1
          omega⟩ with ⟨σ', hM'sum⟩
      refine ⟨Fin.cons σ₀ σ', ?_⟩
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ, ← hM'sum, ← hM_eq]

end Cslib.Combinatorics.GallaiMilgramRobbins
