/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.LogRankDiscrepancyProtocol
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank

/-!
# Tests for `CslibFrontier.Computability.Communication.LogRankDiscrepancyProtocol`

Concrete non-vacuous witnesses over `ℝ` and `ZMod 2`:
1. Submatrix-hereditary Nisan–Wigderson protocol compilers over `ZMod 2` (`EQ₂`) and `ℝ` (`EQ₄`).
2. Basis-zeroing and almost-monochromatic-to-monochromatic reductions on `4 × 4` matrices over
   `ZMod 2`.
3. Multi-step `0 < minorityCount` contraction on a concrete `4 × 4` rank-`2` matrix over `ZMod 2`
   (`minorityCount = 6 → 2 → 1 → 0` at `c = 3`).
-/

open Finset Cslib Cslib.Communication Cslib.BitString

/-! ### Section 1 witnesses: Submatrix-hereditary Nisan–Wigderson compilers -/

/-- Closed-form submatrix-hereditary NW compiler over `ZMod 2` on `EQ₂` (rank `2`). -/
example :
    Protocol.ecomplexityFun (fun x y : Fin 2 => decide (x = y)) ≤
      ((2 * Nat.clog 2 2 * (2 + Nat.clog 2 2 + 2) + 2 : ℕ) : ℕ∞) := by
  have hmono : SubmatrixMonoDensity (ZMod 2) (fun x y : Fin 2 => decide (x = y)) (fun _ => 2) := by
    intro S T hS hT
    obtain ⟨x₀, hx₀⟩ := hS
    obtain ⟨y₀, hy₀⟩ := hT
    refine ⟨{x₀}, {y₀}, decide (x₀ = y₀),
      Finset.singleton_subset_iff.mpr hx₀, Finset.singleton_subset_iff.mpr hy₀, ?_, ?_⟩
    · intro x hx y hy
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
    · have hSc : #S ≤ 2 := (Finset.card_le_univ S).trans_eq (Fintype.card_fin 2)
      have hTc : #T ≤ 2 := (Finset.card_le_univ T).trans_eq (Fintype.card_fin 2)
      simp only [Finset.card_singleton, one_mul]
      nlinarith
  have hr2 : (communicationMatrix (ZMod 2) fun x y : Fin 2 => decide (x = y)).rank = 2 := by
    have h1 : (communicationMatrix (ZMod 2) fun x y : Fin 2 => decide (x = y)) = 1 := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [h1, Matrix.rank_one, Fintype.card_fin]
  have h := ecomplexityFun_le_of_submatrixMonoDensity (ZMod 2)
    (fun x y : Fin 2 => decide (x = y)) (fun _ => 2) (fun _ _ _ => le_rfl) hmono
  rw [hr2] at h
  exact h

/-- Recurrence submatrix NW compiler on `EQ₄` over `ℝ`. -/
example :
    Protocol.ecomplexityFun (fun x y : Fin 4 => decide (x = y)) ≤ ((8000 : ℕ) : ℕ∞) := by
  have hr4 : (communicationMatrix ℝ fun x y : Fin 4 => decide (x = y)).rank = 4 := by
    have h1 : (communicationMatrix ℝ fun x y : Fin 4 => decide (x = y)) = 1 := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [h1, Matrix.rank_one, Fintype.card_fin]
  have hmono : SubmatrixMonoDensity ℝ (fun x y : Fin 4 => decide (x = y))
      (fun r => 323 * Nat.sqrt r) := by
    intro S T _ _
    obtain ⟨A₀, B₀, b, hm, hd⟩ :=
      exists_monochromatic_rectangle_of_rank (fun (x : S) (y : T) => decide (x.val = y.val))
    rw [Fintype.card_coe, Fintype.card_coe] at hd
    refine ⟨A₀.image Subtype.val, B₀.image Subtype.val, b,
      fun x hx => by obtain ⟨x', _, rfl⟩ := Finset.mem_image.mp hx; exact x'.property,
      fun y hy => by obtain ⟨y', _, rfl⟩ := Finset.mem_image.mp hy; exact y'.property,
      fun x hx y hy => by
        obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
        exact hm x' hx' y' hy', ?_⟩
    rw [Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_image_of_injective _ Subtype.val_injective]
    exact hd
  have h := ecomplexityFun_le_of_submatrixMonoDensity_rec ℝ
    (fun x y : Fin 4 => decide (x = y)) (fun r => 323 * Nat.sqrt r)
    (fun _ _ hle => Nat.mul_le_mul_left 323 (Nat.sqrt_le_sqrt hle))
    (fun r => 2000 * r) (by omega)
    (fun r hr2 => by
      have hsr : Nat.sqrt r ≤ r := Nat.sqrt_le_self r
      have hcl : Nat.clog 2 r ≤ r := Nat.clog_le_of_le_pow (Nat.le_of_lt Nat.lt_two_pow_self)
      omega)
    hmono 4 (by rw [hr4])
  simpa using h

/-! ### Section 2 witnesses: Basis-zeroing and almost-monochromatic reduction -/

/-- Basis-zeroing on a concrete `4 × 4` rank-`1` single-entry matrix over `ZMod 2` (`nnz = 1`,
`4 * 1 * 1 ≤ 16`), yielding a zero rectangle `A × B` with `4 ≤ 2 * #A` and `4 ≤ 2 * #B`. -/
example :
    let M : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
      Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0
    ∃ (A B : Finset (Fin 4)), (∀ x ∈ A, ∀ y ∈ B, M x y = 0) ∧ 4 ≤ 2 * #A ∧ 4 ≤ 2 * #B := by
  let M : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
    Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0
  have hrank : M.rank ≤ 1 := by
    have hmul : M = Matrix.vecMulVec (fun i : Fin 4 => if i = 0 then (1 : ZMod 2) else 0)
        (fun j : Fin 4 => if j = 0 then (1 : ZMod 2) else 0) := by
      ext i j
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [M, Matrix.vecMulVec_apply, hi, hj]
    rw [hmul]
    exact Matrix.rank_vecMulVec_le _ _
  have hnnz : #{q : Fin 4 × Fin 4 | M q.1 q.2 ≠ 0} = 1 := by decide
  have hsparse : 4 * M.rank * #{q : Fin 4 × Fin 4 | M q.1 q.2 ≠ 0} ≤
      Fintype.card (Fin 4) * Fintype.card (Fin 4) := by
    rw [hnnz, Fintype.card_fin]
    omega
  simpa only [Fintype.card_fin] using exists_zero_rectangle_of_rank_mul_nnz_le M hsparse

/-- Almost-`true` `4 × 4` Boolean function over `ZMod 2` (`rank ≤ 2`, 1 false entry,
`4 * (2 + 1) * 1 = 12 ≤ 16`) contains a `true`-monochromatic rectangle of sides at least `2 × 2`. -/
example :
    let f : Fin 4 → Fin 4 → Bool := fun i j => decide (¬ (i = 0 ∧ j = 0))
    ∃ (A B : Finset (Fin 4)), (∀ x ∈ A, ∀ y ∈ B, f x y = true) ∧ 4 ≤ 2 * #A ∧ 4 ≤ 2 * #B := by
  let f : Fin 4 → Fin 4 → Bool := fun i j => decide (¬ (i = 0 ∧ j = 0))
  have hrank : (communicationMatrix (ZMod 2) f).rank ≤ 2 := by
    let e00 : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
      Matrix.vecMulVec (fun i : Fin 4 => if i = 0 then 1 else 0)
        (fun j : Fin 4 => if j = 0 then 1 else 0)
    let J : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
      Matrix.vecMulVec (fun _ : Fin 4 => 1) (fun _ : Fin 4 => 1)
    have hsub : communicationMatrix (ZMod 2) f = J - e00 := by
      ext i j
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
        simp [f, J, e00, Matrix.vecMulVec_apply, hi, hj]
    rw [hsub]
    have hJ : J.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
    have he : e00.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
    exact (Matrix.rank_sub_le J e00).trans (by omega)
  have herr_cnt : #{q : Fin 4 × Fin 4 | f q.1 q.2 ≠ true} = 1 := by decide
  have herr : 4 * ((communicationMatrix (ZMod 2) f).rank + 1) *
      #{q : Fin 4 × Fin 4 | f q.1 q.2 ≠ true} ≤ Fintype.card (Fin 4) * Fintype.card (Fin 4) := by
    rw [herr_cnt, Fintype.card_fin]
    omega
  simpa only [Fintype.card_fin] using
    exists_monochromatic_of_almost_monochromatic (ZMod 2) f true herr

/-! ### Section 3 witness: Multi-step `0 < minorityCount` contraction -/

/-- Concrete `4 × 4` rank-`2` Boolean matrix (`row 0 = e₁`, `row 1 = e₀`, `row 2 = row 3 = e₀ + e₁`)
exhibiting two consecutive non-monochromatic (`0 < minorityCount`) contraction steps above the
basis-zeroing threshold (`6 → 2 → 1` at `c = 3`), compiling via both
`submatrixMonoDensity_of_minorityContraction` and
`ecomplexityFun_le_lovett_sqrt_clog_of_minorityContraction`. -/
example :
    let multiStepMat : Fin 4 → Fin 4 → Bool := fun i j =>
      match i.val, j.val with
      | 0, 1 => true
      | 1, 0 => true
      | 2, 0 | 2, 1 => true
      | 3, 0 | 3, 1 => true
      | _, _ => false
    minorityCount multiStepMat Finset.univ Finset.univ = 6 ∧
    0 < minorityCount multiStepMat {0, 1} Finset.univ ∧
    minorityCount multiStepMat {0, 1} Finset.univ = 2 ∧
    0 < minorityCount multiStepMat {0, 1} {0, 2, 3} ∧
    minorityCount multiStepMat {0, 1} {0, 2, 3} = 1 ∧
    SubmatrixMonoDensity (ZMod 2) multiStepMat
      (fun r => (3 - 1) * Nat.clog 2 (2 * (r + 1)) * (4 * Nat.sqrt r) + 2) ∧
    Protocol.ecomplexityFun multiStepMat ≤
      ((24 * ((3 - 1) * 4 + 3) * Nat.sqrt 2 * (Nat.clog 2 (2 * (2 + 1)) + 1) : ℕ) : ℕ∞) := by
  let multiStepMat : Fin 4 → Fin 4 → Bool := fun i j =>
    match i.val, j.val with
    | 0, 1 => true
    | 1, 0 => true
    | 2, 0 | 2, 1 => true
    | 3, 0 | 3, 1 => true
    | _, _ => false
  let multiStepNextA : (S T : Finset (Fin 4)) → S.Nonempty → Finset (Fin 4) := fun S T hS =>
    if S = Finset.univ ∧ T = Finset.univ then {0, 1}
    else if S = {0, 1} ∧ T = Finset.univ then {0, 1}
    else {S.min' hS}
  let multiStepNextB : (S T : Finset (Fin 4)) → T.Nonempty → Finset (Fin 4) := fun S T hT =>
    if S = Finset.univ ∧ T = Finset.univ then Finset.univ
    else if S = {0, 1} ∧ T = Finset.univ then {0, 2, 3}
    else {T.min' hT}
  have hsteps :
      minorityCount multiStepMat Finset.univ Finset.univ = 6 ∧
      0 < minorityCount multiStepMat {0, 1} Finset.univ ∧
      minorityCount multiStepMat {0, 1} Finset.univ = 2 ∧
      0 < minorityCount multiStepMat {0, 1} {0, 2, 3} ∧
      minorityCount multiStepMat {0, 1} {0, 2, 3} = 1 := by
    decide
  have hr_le : (communicationMatrix (ZMod 2) multiStepMat).rank ≤ 2 := by
    let u₀ : Fin 4 → ZMod 2 := ![0, 1, 1, 1]
    let v₀ : Fin 4 → ZMod 2 := ![1, 0, 0, 0]
    let u₁ : Fin 4 → ZMod 2 := ![1, 0, 1, 1]
    let v₁ : Fin 4 → ZMod 2 := ![0, 1, 0, 0]
    have hfac : communicationMatrix (ZMod 2) multiStepMat =
        Matrix.vecMulVec u₀ v₀ + Matrix.vecMulVec u₁ v₁ := by
      ext i j
      fin_cases i <;> fin_cases j <;> decide
    rw [hfac]
    have h0 : (Matrix.vecMulVec u₀ v₀).rank ≤ 1 := Matrix.rank_vecMulVec_le u₀ v₀
    have h1 : (Matrix.vecMulVec u₁ v₁).rank ≤ 1 := Matrix.rank_vecMulVec_le u₁ v₁
    exact (Cslib.ForMathlib.Matrix.rank_add_le _ _).trans (by omega)
  have hr_ge : 2 ≤ (communicationMatrix (ZMod 2) multiStepMat).rank := by
    have hsub : (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) =
        (communicationMatrix (ZMod 2) multiStepMat).submatrix ![1, 0] ![0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> decide
    have h := (communicationMatrix (ZMod 2) multiStepMat).rank_submatrix_le_of_finite_width
      ![1, 0] ![0, 1]
    rw [← hsub, Matrix.rank_one, Fintype.card_fin] at h
    exact h
  have hr2 : (communicationMatrix (ZMod 2) multiStepMat).rank = 2 := le_antisymm hr_le hr_ge
  have hcon : SubmatrixMinorityContraction (ZMod 2) multiStepMat 3 (fun r => 4 * Nat.sqrt r) := by
    intro S T hS hT hgt
    set r := (communicationMatrix (ZMod 2) fun (x : S) (y : T) => multiStepMat x.val y.val).rank
    have hr1 : 1 ≤ r := by
      by_contra h0
      have hM0 := Matrix.rank_eq_zero_iff.mp (show r = 0 by omega)
      have hmin0 : minorityCount multiStepMat S T = 0 := by
        unfold minorityCount
        have hT0 : #((S ×ˢ T).filter fun q => multiStepMat q.1 q.2 = true) = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro q hq
          obtain ⟨hxq, hyq⟩ := Finset.mem_product.mp hq
          have hxy := congrFun (congrFun hM0 ⟨q.1, hxq⟩) ⟨q.2, hyq⟩
          simp only [communicationMatrix_apply, Matrix.zero_apply] at hxy
          cases hd : multiStepMat q.1 q.2 <;> simp [hd] at hxy ⊢
        rw [hT0, Nat.min_zero]
      rw [hmin0, mul_zero] at hgt
      omega
    have hpow16 : 16 ≤ 2 ^ (4 * Nat.sqrt r) := by
      have hsr : 1 ≤ Nat.sqrt r := Nat.sqrt_pos.mpr hr1
      exact (by norm_num : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    refine ⟨multiStepNextA S T hS, multiStepNextB S T hT, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [multiStepNextA]
      split_ifs with h1 h2
      · rw [h1.1]; exact Finset.subset_univ _
      · rw [h2.1]
      · exact Finset.singleton_subset_iff.mpr (Finset.min'_mem S hS)
    · dsimp only [multiStepNextB]
      split_ifs with h1 h2
      · rw [h1.2]
      · rw [h2.2]; exact Finset.subset_univ _
      · exact Finset.singleton_subset_iff.mpr (Finset.min'_mem T hT)
    · dsimp only [multiStepNextA]
      split_ifs <;> simp
    · dsimp only [multiStepNextB]
      split_ifs <;> simp
    · dsimp only [multiStepNextA, multiStepNextB]
      split_ifs with h1 h2
      · rw [h1.1, h1.2]
        have hcA : #({0, 1} : Finset (Fin 4)) = 2 := by decide
        have hcB : #(Finset.univ : Finset (Fin 4)) = 4 := by decide
        rw [hcA, hcB]
        omega
      · rw [h2.1, h2.2]
        have hcA : #({0, 1} : Finset (Fin 4)) = 2 := by decide
        have hcT : #(Finset.univ : Finset (Fin 4)) = 4 := by decide
        have hcB : #({0, 2, 3} : Finset (Fin 4)) = 3 := by decide
        rw [hcA, hcT, hcB]
        omega
      · have hSc : #S ≤ 4 := (Finset.card_le_univ S).trans_eq (Fintype.card_fin 4)
        have hTc : #T ≤ 4 := (Finset.card_le_univ T).trans_eq (Fintype.card_fin 4)
        simp only [Finset.card_singleton, one_mul]
        exact (Nat.mul_le_mul hSc hTc).trans hpow16
    · dsimp only [multiStepNextA, multiStepNextB]
      split_ifs with h1 h2
      · rw [h1.1, h1.2]; decide
      · rw [h2.1, h2.2]; decide
      · have hmin0 : minorityCount multiStepMat {S.min' hS} {T.min' hT} = 0 := by
          unfold minorityCount
          cases hm : multiStepMat (S.min' hS) (T.min' hT) <;> simp [hm]
        simp [hmin0]
  refine ⟨hsteps.1, hsteps.2.1, hsteps.2.2.1, hsteps.2.2.2.1, hsteps.2.2.2.2,
    submatrixMonoDensity_of_minorityContraction (ZMod 2) multiStepMat (by omega)
      (fun r => 4 * Nat.sqrt r) (fun _ _ h => Nat.mul_le_mul_left 4 (Nat.sqrt_le_sqrt h)) hcon, ?_⟩
  have h := ecomplexityFun_le_lovett_sqrt_clog_of_minorityContraction (ZMod 2)
    multiStepMat (by omega) 4 hcon
  rw [hr2] at h
  exact h
