/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.SubmatrixRobust
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.Random

/-!
# Invertible submatrix-robust matrices

The restriction of a uniform square matrix over a finite field `K` to any fixed block is uniform.
Combining the finite-field rank tail `Cslib.ForMathlib.Matrix.card_rank_le_mul_lt` with the `1 / 4`
density lower bound on invertible matrices
`Cslib.ForMathlib.Matrix.card_matrix_le_four_mul_card_GL`, a union bound over all pairs
of row and column sets yields an invertible matrix whose every square block has deficiency at most
`t` whenever `16 * 2 ^ (2 * |ι|) ≤ |K| ^ ((t + 1) ^ 2)`.

## Main results

* `Cslib.ForMathlib.Matrix.exists_bijective_submatrixRobust_of_pow_le`: invertible
  submatrix-robust matrices over any finite field `K` whenever
  `16 * 2 ^ (2 * |ι|) ≤ |K| ^ ((t + 1) ^ 2)`.
* `Cslib.ForMathlib.Matrix.exists_bijective_submatrixRobust`: invertible `n × n` binary matrices
  with square-block deficiency at most `⌊√(2 n + 3)⌋` (equal to `⌈√(2 n + 4)⌉ - 1`).
-/

public section

open Matrix

namespace Cslib.ForMathlib.Matrix

open Finset

open Classical in
/-- Count extensions of a block by exchanging its entries with those of an auxiliary matrix. -/
private theorem card_filter_submatrix_mul_le {ι K : Type*} [Fintype ι] [Field K] [Fintype K]
    (S T : Set ι) (L : Finset (Matrix S T K)) :
    #{A : Matrix ι ι K | A.submatrix (Subtype.val : S → ι) (Subtype.val : T → ι) ∈ L} *
      Fintype.card (Matrix S T K) ≤ #L * Fintype.card (Matrix ι ι K) := by
  let swap (p : Matrix ι ι K × Matrix S T K) : Matrix S T K × Matrix ι ι K :=
    (p.1.submatrix Subtype.val Subtype.val, p.1 + extendBlock Subtype.val Subtype.val p.2)
  have hinj : Function.Injective swap := fun ⟨A, B⟩ ⟨C, D⟩ h => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    have h₃ := congrArg
      (fun M : Matrix ι ι K => M.submatrix (Subtype.val : S → ι) (Subtype.val : T → ι)) h₂
    simp only [submatrix_add, Pi.add_apply,
      submatrix_extendBlock Subtype.val_injective Subtype.val_injective, h₁] at h₃
    exact Prod.ext (add_right_cancel (add_left_cancel h₃ ▸ h₂)) (add_left_cancel h₃)
  rw [← card_univ (α := Matrix S T K), ← card_univ (α := Matrix ι ι K),
    ← card_product, ← card_product]
  exact card_le_card_of_injOn swap
    (fun p hp => mem_product.mpr ⟨(mem_filter.mp (mem_product.mp hp).1).2, mem_univ _⟩)
    hinj.injOn

open Classical in
/-- For a fixed square block, the fraction of matrices with deficiency greater than `t` is
strictly below `4 / |K| ^ ((t + 1) ^ 2)`. -/
private theorem card_deficient_block_mul_lt {ι K : Type*} [Fintype ι] [Field K] [Fintype K]
    (S T : Set ι) (t : ℕ) :
    #{A : Matrix ι ι K | S.ncard = T.ncard ∧ A.blockRank S T + t < S.ncard} *
      Fintype.card K ^ ((t + 1) ^ 2) < 4 * Fintype.card (Matrix ι ι K) := by
  by_cases h : S.ncard = T.ncard ∧ t < S.ncard
  · set r := S.ncard - (t + 1)
    set L : Finset (Matrix S T K) := {B : Matrix S T K | B.rank ≤ r}
    have hcount := card_rank_le_mul_lt (m := S) (n := T) (K := K) r
    have hcard : Fintype.card (Matrix S T K) = Fintype.card K ^ (S.ncard * T.ncard) := by
      change Fintype.card (S → T → K) = _
      rw [Fintype.card_fun, Fintype.card_fun, ← pow_mul, mul_comm,
        Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard]
    rw [Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard, ← hcard, ← h.1,
      show S.ncard - r = t + 1 by omega, ← sq] at hcount
    have hext := (Nat.mul_le_mul_right (Fintype.card (Matrix S T K)) (card_le_card (s :=
        {A : Matrix ι ι K | S.ncard = T.ncard ∧ A.blockRank S T + t < S.ncard}) fun A hA => by
      have hd := (mem_filter.mp hA).2.2
      rw [blockRank_eq_rank] at hd
      exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩)).trans
      (card_filter_submatrix_mul_le S T L)
    refine Nat.lt_of_mul_lt_mul_right (a := Fintype.card (Matrix S T K)) ?_
    calc _ = #{A : Matrix ι ι K | S.ncard = T.ncard ∧ A.blockRank S T + t < S.ncard} *
          Fintype.card (Matrix S T K) * Fintype.card K ^ ((t + 1) ^ 2) := mul_right_comm ..
      _ ≤ #L * Fintype.card K ^ ((t + 1) ^ 2) * Fintype.card (Matrix ι ι K) :=
          (Nat.mul_le_mul_right _ hext).trans_eq (mul_right_comm ..)
      _ < _ := (Nat.mul_lt_mul_of_pos_right hcount Fintype.card_pos).trans_eq (mul_right_comm ..)
  · rw [filter_false_of_mem fun A _ hA => h ⟨hA.1, by omega⟩, card_empty, zero_mul]
    exact Nat.mul_pos (by decide) Fintype.card_pos

/-- A sufficient finite-field condition for simultaneous invertibility and square-block
robustness. The two factors of four come from the rank tail and the density of units. -/
theorem exists_bijective_submatrixRobust_of_pow_le {ι K : Type*} [Fintype ι] [Field K] [Fintype K]
    {t : ℕ} (h : 16 * 2 ^ (2 * Fintype.card ι) ≤ Fintype.card K ^ ((t + 1) ^ 2)) :
    ∃ A : Matrix ι ι K, Function.Bijective A.mulVec ∧ A.SubmatrixRobust t := by
  classical
  let D (p : Set ι × Set ι) : Finset (Matrix ι ι K) :=
    {A | p.1.ncard = p.2.ncard ∧ A.blockRank p.1 p.2 + t < p.1.ncard}
  let bad := univ.biUnion D
  let good := univ.image (fun A : GL ι K => A.val)
  have hgood : Fintype.card (Matrix ι ι K) ≤ 4 * #good := by
    simpa only [good, card_image_of_injective _ Units.val_injective, card_univ,
      Nat.card_eq_fintype_card] using card_matrix_le_four_mul_card_GL (n := ι) (K := K)
  have hlt : #bad < #good := by
    refine Nat.lt_of_mul_lt_mul_right (a := Fintype.card K ^ ((t + 1) ^ 2)) ?_
    calc #bad * Fintype.card K ^ ((t + 1) ^ 2)
        ≤ ∑ p, #(D p) * Fintype.card K ^ ((t + 1) ^ 2) :=
          (Nat.mul_le_mul_right _ card_biUnion_le).trans_eq (sum_mul ..)
      _ < ∑ _p : Set ι × Set ι, 4 * (4 * #good) :=
          sum_lt_sum_of_nonempty univ_nonempty fun p _ =>
            (card_deficient_block_mul_lt (K := K) p.1 p.2 t).trans_le
              (Nat.mul_le_mul_left 4 hgood)
      _ = #good * (16 * 2 ^ (2 * Fintype.card ι)) := by
          rw [sum_const, smul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_set,
            two_mul, pow_add]
          ring
      _ ≤ _ := Nat.mul_le_mul_left _ h
  obtain ⟨A, hA, hbad⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨U, _, rfl⟩ := mem_image.mp hA
  refine ⟨U.val, ⟨mulVec_injective_iff_isUnit.mpr U.isUnit,
    mulVec_surjective_iff_isUnit.mpr U.isUnit⟩, fun S T hST => le_of_not_gt fun hgt => ?_⟩
  exact hbad <| mem_biUnion.mpr ⟨(S, T), mem_univ _, mem_filter.mpr ⟨mem_univ _, hST, hgt⟩⟩

/-- Invertible `n × n` binary matrices with square-block deficiency at most `⌊√(2 n + 3)⌋`. -/
theorem exists_bijective_submatrixRobust (n : ℕ) :
    ∃ A : Matrix (Fin n) (Fin n) (ZMod 2), Function.Bijective A.mulVec ∧
      A.SubmatrixRobust (Nat.sqrt (2 * n + 3)) := by
  refine exists_bijective_submatrixRobust_of_pow_le ?_
  rw [ZMod.card, Fintype.card_fin, show 16 = 2 ^ 4 by rfl, ← pow_add]
  have h := Nat.lt_succ_sqrt' (2 * n + 3)
  rw [Nat.succ_eq_add_one] at h
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Cslib.ForMathlib.Matrix
