/-
Copyright (c) 2026 Swarm Tips Research. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: corsur
-/

module
-- upstream: candidate (Mathlib, bilinear complexity: W-state border rank vs rank separation)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Degeneration
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.GeometricBorderRank
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Rank
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Specialization
import Mathlib.Algebra.Field.ZMod -- shake: keep
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The `W`-state tensor and border-rank vs. exact-rank separation (`2 < 3`)

The three-qubit `W`-state tensor
`wState R = e₀ ⊗ e₀ ⊗ e₁ + e₀ ⊗ e₁ ⊗ e₀ + e₁ ⊗ e₀ ⊗ e₀` on `Fin 2 × Fin 2 × Fin 2`
separates border rank from exact tensor rank over every field `K` (including characteristic `2`);
see [Bürgisser, Clausen, Shokrollahi][BurgisserClausenShokrollahi1997], §15.4:

1. **Degeneration and exact geometric border rank `2`:** Over `R[ε]`, the two-term degeneration
   `(e₀ + ε e₁) ⊗ (e₀ + ε e₁) ⊗ (e₀ + ε e₁) - e₀ ⊗ e₀ ⊗ e₀ = ε · wState + ε² · E` witnesses
   `IsDegen 1 (wState R) (unit 2)` (`isDegen_wState_unit_two`). Combining this with the general
   bridge `IsDegen.geometricBorderRankLE` from `GeometricBorderRank.lean` yields
   `GeometricBorderRankLE 2 (wState K)`. Conversely, the `2 × 2` output slice
   `M₀ = !![0, 1; 1, 0]` has determinant `-1 ≠ 0` over every field `K`, so
   `GeometricBorderRankLE.card_le_of_minor` rules out `GeometricBorderRankLE 1 (wState K)`
   (`not_geometricBorderRankLE_one_wState`).
2. **Exact rank `3`:** `wState` has an explicit 3-term decomposition (`rank_three_wState`), while
   comparing the two output slices `M₀ = !![0, 1; 1, 0]` and `M₁ = !![1, 0; 0, 0]` rules out any
   2-term decomposition over any field `K` (`not_rank_two_wState`): if `M_k = A * D_k * B`, then
   `det M₀ = -1 ≠ 0` forces `A`, `D₀`, and `B` to be invertible, so `B * N = D * B` for
   `N = M₀ * M₁ = !![0, 0; 1, 0]` and diagonal `D = D₀⁻¹ * D₁`. Comparing entries `(t, 0)` and
   `(t, 1)` gives `B t 1 = d t * B t 0` and `0 = d t * B t 1`, whence `(B t 1) * (B t 1) = 0` and
   `B t 1 = 0` for both `t : Fin 2`, contradicting `det B ≠ 0`.

## Main definitions

* `Cslib.Tensor.wState`: the three-qubit `W`-state tensor on `Fin 2 × Fin 2 × Fin 2`.

## Main results

* `Cslib.Tensor.isDegen_wState_unit_two`: `IsDegen 1 (wState R) (unit 2)` over any `CommRing R`.
* `Cslib.Tensor.geometricBorderRankLE_wState_two`: `GeometricBorderRankLE 2 (wState K)`.
* `Cslib.Tensor.not_geometricBorderRankLE_one_wState`: `¬ GeometricBorderRankLE 1 (wState K)`
  over every field `K`.
* `Cslib.Tensor.not_rank_two_wState`: `¬ Rank 2 (wState K)` over every field `K`.
* `Cslib.Tensor.rank_three_wState`, `Cslib.Tensor.rank_wState`: `Rank 3 (wState R)` and
  `rank (wState K) = 3`.
* `Cslib.Tensor.exists_isDegen_unit_two_and_not_rank_two`: existence of a tensor in
  `Fin 2 × Fin 2 × Fin 2` separating exact geometric border rank `2` from exact rank `3` over
  every field `K`.
-/

public section

namespace Cslib.Tensor

open Matrix Polynomial

/-- The three-qubit `W`-state tensor `e₀ ⊗ e₀ ⊗ e₁ + e₀ ⊗ e₁ ⊗ e₀ + e₁ ⊗ e₀ ⊗ e₀` on
`Fin 2 × Fin 2 × Fin 2`. -/
@[expose] def wState (R : Type*) [Zero R] [One R] : Tensor R (Fin 2) (Fin 2) (Fin 2) :=
  fun i j k => if i.val + j.val + k.val = 1 then 1 else 0

@[simp] theorem wState_apply (R : Type*) [Zero R] [One R] (i j k : Fin 2) :
    wState R i j k = if i.val + j.val + k.val = 1 then 1 else 0 :=
  rfl

/-- Classic two-term order-`1` degeneration of `unit 2` to `wState R` over any commutative ring `R`:
`(e₀ + ε e₁) ⊗ (e₀ + ε e₁) ⊗ (e₀ + ε e₁) - e₀ ⊗ e₀ ⊗ e₀ = ε · wState R + ε² · E`. -/
theorem isDegen_wState_unit_two (R : Type*) [CommRing R] : IsDegen 1 (wState R) (unit 2) := by
  let α : Matrix (Fin 2) (Fin 2) R[X] :=
    Matrix.of fun t i =>
      if t.val = 0 then (if i.val = 0 then 1 else Polynomial.X)
      else (if i.val = 0 then 1 else 0)
  let γ : Matrix (Fin 2) (Fin 2) R[X] :=
    Matrix.of fun k t =>
      if t.val = 0 then (if k.val = 0 then 1 else Polynomial.X)
      else (if k.val = 0 then -1 else 0)
  let E : Tensor R[X] (Fin 2) (Fin 2) (Fin 2) :=
    fun i j k =>
      if i.val + j.val + k.val = 2 then 1
      else if i.val + j.val + k.val = 3 then Polynomial.X
      else 0
  refine ⟨α, α, γ, E, ?_⟩
  rw [map_unit, pow_one]
  funext i j k
  rw [restrict_unit]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [α, γ, E, wState_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Tensor.map_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
      Nat.add_zero, Nat.zero_add, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte,
      map_one, map_zero] <;>
    ring

/-- The `W`-state tensor has geometric border rank at most `2` over every field `K`. -/
theorem geometricBorderRankLE_wState_two (K : Type*) [Field K] :
    GeometricBorderRankLE 2 (wState K) :=
  (isDegen_wState_unit_two K).geometricBorderRankLE (IsRestriction.refl (unit 2))

/-- The `W`-state tensor does not have geometric border rank `≤ 1` over any field `K`
(regardless of characteristic), so its exact geometric border rank is `2`. -/
theorem not_geometricBorderRankLE_one_wState (K : Type*) [Field K] :
    ¬ GeometricBorderRankLE 1 (wState K) := by
  intro h
  have hdet : (coordinateMatrix (wState K) (fun i j : Fin 2 => (i, j, 0))).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp [coordinateMatrix, wState]
  have hle := h.card_le_of_minor (fun i j : Fin 2 => (i, j, 0)) hdet fun S hr =>
    hr.swap13.rank_flattening_submatrix_le id (fun _ => 0) id
  simp at hle

/-- The `W`-state tensor does not have exact rank `≤ 2` over any field `K` (regardless of
characteristic). -/
theorem not_rank_two_wState (K : Type*) [Field K] : ¬ Rank 2 (wState K) := by
  rintro ⟨α, β, γ, h⟩
  let A : Matrix (Fin 2) (Fin 2) K := αᵀ
  let D₀ : Matrix (Fin 2) (Fin 2) K := Matrix.diagonal (γ 0)
  let D₁ : Matrix (Fin 2) (Fin 2) K := Matrix.diagonal (γ 1)
  let M₀ : Matrix (Fin 2) (Fin 2) K := !![0, 1; 1, 0]
  let M₁ : Matrix (Fin 2) (Fin 2) K := !![1, 0; 0, 0]
  have hslice (k : Fin 2) :
      A * Matrix.diagonal (γ k) * β = Matrix.of fun i j => wState K i j k := by
    ext i j
    have hij := congrFun (congrFun (congrFun h i) j) k
    rw [restrict_unit] at hij
    simp only [Matrix.of_apply]
    rw [← hij, Matrix.mul_apply]
    simp only [A, Matrix.mul_diagonal, Matrix.transpose_apply, Fin.sum_univ_two]
    ring
  have hM₀ : A * D₀ * β = M₀ := by
    refine (hslice 0).trans ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M₀]
  have hM₁ : A * D₁ * β = M₁ := by
    refine (hslice 1).trans ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M₁]
  have hdet : (A * D₀).det * β.det = -1 := by
    rw [← Matrix.det_mul, hM₀, Matrix.det_fin_two]
    simp [M₀]
  have hmul_ne : (A * D₀).det * β.det ≠ 0 := by rw [hdet]; simp
  have hAD₀_ne : (A * D₀).det ≠ 0 := left_ne_zero_of_mul hmul_ne
  have hβ_ne : β.det ≠ 0 := right_ne_zero_of_mul hmul_ne
  have hD₀_diag : γ 0 0 * γ 0 1 ≠ 0 := by
    have hD₀_ne : D₀.det ≠ 0 := right_ne_zero_of_mul (by rwa [← Matrix.det_mul])
    simpa [D₀, Matrix.det_diagonal, Fin.prod_univ_two] using hD₀_ne
  have hγ0 : γ 0 0 ≠ 0 := left_ne_zero_of_mul hD₀_diag
  have hγ1 : γ 0 1 ≠ 0 := right_ne_zero_of_mul hD₀_diag
  let d : Fin 2 → K := fun t => γ 1 t / γ 0 t
  let D : Matrix (Fin 2) (Fin 2) K := Matrix.diagonal d
  have hD : D₀ * D = D₁ := by
    ext t s
    fin_cases t <;> fin_cases s <;>
      simp [D₀, D₁, D, d, mul_div_cancel₀ _ hγ0, mul_div_cancel₀ _ hγ1]
  let N : Matrix (Fin 2) (Fin 2) K := M₀ * M₁
  have hM₀sq : M₀ * M₀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M₀]
  have hconj : β * N = D * β := by
    have hmul : (A * D₀) * (β * N) = (A * D₀) * (D * β) := by
      calc (A * D₀) * (β * N)
          = (A * D₀ * β) * (M₀ * M₁) := by simp only [N, Matrix.mul_assoc]
        _ = (M₀ * M₀) * M₁ := by rw [hM₀, Matrix.mul_assoc]
        _ = M₁ := by rw [hM₀sq, Matrix.one_mul]
        _ = A * D₁ * β := hM₁.symm
        _ = (A * D₀) * (D * β) := by rw [← hD]; simp only [Matrix.mul_assoc]
    have hcancel := congrArg ((A * D₀)⁻¹ * ·) hmul
    simpa only [Matrix.nonsing_inv_mul_cancel_left _ _ (IsUnit.mk0 _ hAD₀_ne)] using hcancel
  have hβ1 (t : Fin 2) : β t 1 = 0 := by
    have h0 : β t 1 = d t * β t 0 := by
      have h0' := congrFun (congrFun hconj t) 0
      rw [Matrix.diagonal_mul] at h0'
      simpa [N, M₀, M₁, Matrix.mul_apply, Fin.sum_univ_two] using h0'
    have h1 : 0 = d t * β t 1 := by
      have h1' := congrFun (congrFun hconj t) 1
      rw [Matrix.diagonal_mul] at h1'
      simpa only [N, M₀, M₁, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_zero, zero_mul, add_zero, zero_add] using h1'
    have hsq : β t 1 * β t 1 = 0 := by
      calc β t 1 * β t 1
          = (d t * β t 0) * β t 1 := by rw [← h0]
        _ = β t 0 * (d t * β t 1) := by ring
        _ = 0 := by rw [← h1, mul_zero]
    exact mul_self_eq_zero.mp hsq
  exact hβ_ne (by rw [Matrix.det_fin_two, hβ1 0, hβ1 1]; ring)

/-- Explicit three-term rank decomposition of `wState R` over any commutative semiring `R`. -/
theorem rank_three_wState (R : Type*) [CommSemiring R] : Rank 3 (wState R) := by
  let α : Matrix (Fin 3) (Fin 2) R := !![1, 0; 1, 0; 0, 1]
  let β : Matrix (Fin 3) (Fin 2) R := !![1, 0; 0, 1; 1, 0]
  let γ : Matrix (Fin 2) (Fin 3) R := !![0, 1, 1; 1, 0, 0]
  refine ⟨α, β, γ, ?_⟩
  funext i j k
  rw [restrict_unit]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [α, β, γ, Fin.sum_univ_three]

/-- Over every field `K`, the exact tensor rank of `wState K` is `3`. -/
theorem rank_wState (K : Type*) [Field K] : rank (wState K) = 3 := by
  apply le_antisymm (rank_le_iff.mpr (rank_three_wState K))
  by_contra! hlt
  exact not_rank_two_wState K (rank_le_iff.mp (Nat.lt_succ_iff.mp hlt))

/-- Over every field `K`, there exists a tensor in `Fin 2 × Fin 2 × Fin 2` with exact geometric
border rank `2` (and order-`1` degeneration from `unit 2`) and exact tensor rank `3`. -/
theorem exists_isDegen_unit_two_and_not_rank_two (K : Type*) [Field K] :
    ∃ T : Tensor K (Fin 2) (Fin 2) (Fin 2),
      IsDegen 1 T (unit 2) ∧ GeometricBorderRankLE 2 T ∧ ¬ GeometricBorderRankLE 1 T ∧
        Rank 3 T ∧ ¬ Rank 2 T :=
  ⟨wState K, isDegen_wState_unit_two K, geometricBorderRankLE_wState_two K,
    not_geometricBorderRankLE_one_wState K, rank_three_wState K, not_rank_two_wState K⟩

/-! ### Concrete field instantiations and boundary witnesses -/

-- Concrete bilinear evaluation and exact geometric border rank `2` vs. exact rank `3` over `ℚ`
-- (characteristic `0`) and `ZMod 2` (characteristic `2`).
private example :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    (wState ℚ).bil ![2, 3] ![5, 7] 0 = 29 ∧ (wState ℚ).bil ![2, 3] ![5, 7] 1 = 10 ∧
      (GeometricBorderRankLE 2 (wState ℚ) ∧ ¬ GeometricBorderRankLE 1 (wState ℚ) ∧
        rank (wState ℚ) = 3) ∧
      (GeometricBorderRankLE 2 (wState (ZMod 2)) ∧
        ¬ GeometricBorderRankLE 1 (wState (ZMod 2)) ∧ rank (wState (ZMod 2)) = 3) := by
  intro _
  refine ⟨?_, ?_,
    ⟨geometricBorderRankLE_wState_two ℚ, not_geometricBorderRankLE_one_wState ℚ, rank_wState ℚ⟩,
    ⟨geometricBorderRankLE_wState_two (ZMod 2), not_geometricBorderRankLE_one_wState (ZMod 2),
      rank_wState (ZMod 2)⟩⟩
  · simp only [bil, wState, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.reduceEqDiff,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul,
      zero_mul, add_zero, zero_add]
    ring
  · simp only [bil, wState, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.reduceEqDiff,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul,
      zero_mul, add_zero]
    ring

-- Boundary witness: exact rank is not preserved by order-`1` degeneration (`unit 2` has exact
-- rank `2`, yet `IsDegen 1 (wState ℚ) (unit 2)` has `¬ Rank 2`).
private example :
    Rank 2 (unit 2 : Tensor ℚ _ _ _) ∧
      ¬ Rank 1 (unit 2 : Tensor ℚ _ _ _) ∧
      IsDegen 1 (wState ℚ) (unit 2) ∧
      ¬ Rank 2 (wState ℚ) := by
  refine ⟨IsRestriction.refl (unit 2), fun h1 => ?_, isDegen_wState_unit_two ℚ,
    not_rank_two_wState ℚ⟩
  have hle := h1.rank_flattening_submatrix_le (id : Fin 2 → _) id id
  have hid : (Matrix.of fun i j : Fin 2 => (unit 2 : Tensor ℚ _ _ _) j j i) = 1 := by
    ext i j
    simp [unit, Matrix.one_apply, eq_comm]
  simp only [id_eq] at hle
  rw [hid, Matrix.rank_one, Fintype.card_fin] at hle
  omega

-- Boundary witness: each individual output slice of `wState ℚ` has rank at most `2` (slice `0`
-- has rank `2` and slice `1` has rank `1`), so only their simultaneous coupling obstructs rank `2`.
private example :
    Rank 2 (fun i j k : Fin 2 => if k = 0 then wState ℚ i j 0 else 0) ∧
      Rank 1 (fun i j k : Fin 2 => if k = 1 then wState ℚ i j 1 else 0) := by
  refine ⟨⟨!![1, 0; 0, 1], !![0, 1; 1, 0], !![1, 1; 0, 0], ?_⟩,
      ⟨!![1, 0], !![1, 0], !![0; 1], ?_⟩⟩
  · ext i j k
    rw [restrict_unit]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [wState, Fin.sum_univ_two]
  · ext i j k
    rw [restrict_unit]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [wState]

end Cslib.Tensor
