/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Lifting.Multilinear
public import Mathlib.LinearAlgebra.Matrix.Rank
public import CslibFrontier.Computability.Communication.Lifting.BalancedTable
import CslibFrontier.Computability.Communication.Lifting.AlternatingTree
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Computability.Communication.Lifting.TensorLevels
import Mathlib.Tactic.Ring

/-!
# From multilinear degree to rank with a fixed index gadget

Suppose a polynomial with nonzero full coefficient agrees on each answer set with
a polynomial missing at least `d` variables per monomial. We exhibit a matrix on repeated
inputs to a fixed index gadget, over the original field. Let `k` be a factor by which
a common upper bound on the local ranks covers the rank of this matrix.

In the tensor bases of the alternating tree, a monomial missing `a` variables only contributes
at pairs of levels summing to `2 * K + a`. Thus the full coefficient gives a diagonal block,
whereas each local matrix is supported on high rows or high columns. Choose `K` by counting
levels. Only the auxiliary matrix grows with the degree. The communicated letters stay fixed.

## Main results

* `exists_rank_gap` gives `2 ^ (d / 4) ≤ 6 * k` on unrestricted sixteen-letter tables.
* `Spaced.exists_rank_gap` gives `2 ^ (d / 12) ≤ 18 * k` on balanced eight-letter tables.
-/

public section

namespace Cslib.Communication.Lifting

open Finset

universe u

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {F : Type*} [Field F] {Z : Type}

private def monomialMatrix (G : Z → Z → Bool)
    (W : ℕ → Matrix Z Z F) (K : ℕ) (S : Finset ι) :
    Matrix (ι → Z) (ι → Z) F :=
  Matrix.of fun a b =>
    witness ι W K a b * ∏ i ∈ S, (if G (a i) (b i) then (1 : F) else 0)

private def lifted (G : Z → Z → Bool)
    (W : ℕ → Matrix Z Z F) (K : ℕ) (c : Finset ι → F) :=
  ∑ S, c S • monomialMatrix G W K S

private theorem lifted_apply (G : Z → Z → Bool)
    (W : ℕ → Matrix Z Z F) (K : ℕ) (c : Finset ι → F)
    (a b : ι → Z) :
    lifted G W K c a b = witness ι W K a b * evalMultilinear c (fun i => G (a i) (b i)) := by
  rw [lifted, Matrix.sum_apply, evalMultilinear, Finset.mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, monomialMatrix, Matrix.of_apply, mul_left_comm]

private theorem transform_apply [Fintype Z] (G : Z → Z → Bool)
    (W : ℕ → Matrix Z Z F) (K : ℕ) (c : Finset ι → F)
    (L R : Matrix (ι → Z) (ι → Z) F) (a b : ι → Z) :
    (L * lifted G W K c * R) a b =
      ∑ S, c S * (L * monomialMatrix G W K S * R) a b := by
  rw [lifted, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]

-- Every b levels buy one factor of two in the ratio of the ranks.
private theorem rank_ratio {a b p s t k : ℕ}
    (hp : 0 < p) (hb : 2 * p ^ b ≤ (p + 1) ^ b)
    (hs : 0 < s) (ht : t * (p + 1) ^ (b * a) ≤ s * p ^ (b * a) * (p + 1))
    (hk : s ≤ k * (2 * t)) : 2 ^ a ≤ 2 * (p + 1) * k := by
  have hpow : 2 ^ a * p ^ (b * a) ≤ (p + 1) ^ (b * a) := by
    rw [pow_mul, pow_mul (p + 1), ← mul_pow]
    exact Nat.pow_le_pow_left hb _
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hs (Nat.pow_pos hp) : 0 < s * p ^ (b * a))
  calc
    2 ^ a * (s * p ^ (b * a)) = s * (2 ^ a * p ^ (b * a)) := by ring
    _ ≤ s * (p + 1) ^ (b * a) := Nat.mul_le_mul_left s hpow
    _ ≤ k * (2 * t) * (p + 1) ^ (b * a) := Nat.mul_le_mul_right _ hk
    _ = 2 * k * (t * (p + 1) ^ (b * a)) := by ring
    _ ≤ 2 * k * (s * p ^ (b * a) * (p + 1)) := Nat.mul_le_mul_left _ ht
    _ = 2 * (p + 1) * k * (s * p ^ (b * a)) := by ring

-- The forest enters only through the count and the single-coordinate identities.
private theorem gap_of_tree [Fintype Z] [DecidableEq Z] {I X Y : Type*}
    {d H k a b p : ℕ} (level : Z → ℕ) (g : X → Y → Bool)
    (c : Finset ι → F) (e : I → Finset ι → F)
    (hc : c univ ≠ 0) (he : ∀ i S, Fintype.card ι < S.card + d → e i S = 0)
    (hp : 0 < p) (hb : 2 * p ^ b ≤ (p + 1) ^ b) (ha : 2 * (b * a) ≤ d)
    (hk : k < H) (hs : 0 < #{x : ι → Z | wt level x = k})
    (ht : #{x : ι → Z | k + b * a ≤ wt level x} * (p + 1) ^ (b * a) ≤
      #{x : ι → Z | wt level x = k} * p ^ (b * a) * (p + 1))
    (tree : ∃ (x : Z → X) (y : Z → Y) (L R : Matrix Z Z F)
      (W : ℕ → Matrix Z Z F) (L' R' : Matrix Z Z F),
      L' * L = 1 ∧ R * R' = 1 ∧
      (∀ j, j < H → ∀ a b,
        (L * (Matrix.of fun s t => if g (x s) (y t) then W j s t else 0) * R) a b =
          if a = b ∧ level a = j then 1 else 0) ∧
      (∀ j, j < H → ∀ a b, level a + level b ≠ 2 * j + 1 → (L * W j * R) a b = 0)) :
    ∃ (A : Type u) (_ : Fintype A) (x : A → ι → X) (y : A → ι → Y)
      (M : Matrix A A F) (N : I → Matrix A A F) (r : ℕ),
      (∀ u v i, evalMultilinear c (fun j => g (x u j) (y v j)) =
        evalMultilinear (e i) (fun j => g (x u j) (y v j)) → M u v = N i u v) ∧
      (∀ i, (N i).rank ≤ r) ∧ ∀ l : ℕ, M.rank ≤ l * r → 2 ^ a ≤ 2 * (p + 1) * l := by
  obtain ⟨x, y, L, R, W, L', R', hL, hR, hd, hu⟩ := tree
  let G := fun s t => g (x s) (y t)
  let U := Cslib.Tensor.piKronecker (fun _ : ι => L)
  let V := Cslib.Tensor.piKronecker (fun _ : ι => R)
  let M := lifted (ι := ι) G W k
  let tail := univ.filter fun z : ι → Z => k + b * a ≤ wt level z
  have hr (f : Finset ι → F) : (U * M f * V).rank = (M f).rank := by
    have hU : Cslib.Tensor.piKronecker (fun _ : ι => L') * U = 1 := by
      simp only [U, Cslib.Tensor.piKronecker_mul, hL, Cslib.Tensor.piKronecker_one]
    have hV : V * Cslib.Tensor.piKronecker (fun _ : ι => R') = 1 := by
      simp only [V, Cslib.Tensor.piKronecker_mul, hR, Cslib.Tensor.piKronecker_one]
    rw [Matrix.rank_mul_eq_left_of_isUnit_det V _ (Matrix.isUnit_det_of_right_inverse hV),
      Matrix.rank_mul_eq_right_of_isUnit_det U _ (Matrix.isUnit_det_of_left_inverse hU)]
  refine ⟨ι → Z, inferInstance, fun a j => x (a j), fun b j => y (b j),
    M c, fun i => M (e i), 2 * tail.card, ?_, ?_, ?_⟩
  · intro a b i hi
    dsimp only [M]
    rw [lifted_apply, lifted_apply]
    exact congrArg (witness ι W k a b * ·) hi
  · intro i
    rw [← hr]
    apply Cslib.ForMathlib.Matrix.rank_le_two_mul_card_of_zero_block _ tail
    intro a ha b hb
    simp only [tail, mem_filter, mem_univ, true_and] at ha hb
    dsimp only [M]
    rw [transform_apply]
    refine sum_eq_zero fun S _ => ?_
    by_cases h : Fintype.card ι < S.card + d
    · rw [he i S h, zero_mul]
    · apply mul_eq_zero_of_right
      exact witness_zero level (G := G) hk hd hu S a b (by omega)
  · intro l hl
    apply rank_ratio hp hb hs ht
    refine le_trans ?_ hl
    rw [← hr]
    apply Cslib.ForMathlib.Matrix.card_le_rank_of_diagonal_block _ _ hc
    intro a ha b hb
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    dsimp only [M]
    rw [transform_apply, sum_eq_single univ]
    · unfold monomialMatrix U V
      rw [witness_full level (G := G) hk hd]
      simp [ha']
    · intro S _ hS
      have hlt : S.card < Fintype.card ι := by
        simpa using card_lt_card (ssubset_univ_iff.mpr hS)
      apply mul_eq_zero_of_right
      exact witness_zero level (G := G) hk hd hu S a b (by omega)
    · simp

omit [DecidableEq ι] in
/-- An all-field rank witness from a degree gap. The restriction maps may repeat rows and
columns. In particular any cover of the rank by `k` local rank budgets costs exponentially
many terms in `d`. -/
theorem exists_rank_gap {I : Type*} {d : ℕ} (c : Finset ι → F) (e : I → Finset ι → F)
    (hc : c univ ≠ 0) (he : ∀ i S, Fintype.card ι < S.card + d → e i S = 0) :
    ∃ (A : Type u) (_ : Fintype A) (x : A → ι → Fin 16) (y : A → ι → Fin 16 → Bool)
      (M : Matrix A A F) (N : I → Matrix A A F) (r : ℕ),
      (∀ a b i, evalMultilinear c (fun j => y b j (x a j)) =
        evalMultilinear (e i) (fun j => y b j (x a j)) → M a b = N i a b) ∧
      (∀ i, (N i).rank ≤ r) ∧ ∀ k : ℕ, M.rank ≤ k * r → 2 ^ (d / 4) ≤ 6 * k := by
  classical
  obtain ⟨H, k, hk, hs, ht⟩ := exists_level_count ι (2 * (d / 4))
  exact gap_of_tree (a := d / 4) (b := 2) (p := 2) (@level H)
    (fun (i : Fin 16) (y : Fin 16 → Bool) => y i) c e hc he
    (by decide) (by decide) (by omega) hk hs ht (exists_alternatingTree F H)

namespace Spaced

omit [DecidableEq ι] in
/-- An all-field rank witness from a degree gap. The restriction maps may repeat rows and
columns. In particular any cover of the rank by `k` local rank budgets costs exponentially
many terms in `d`. -/
theorem exists_rank_gap {I : Type*} {d : ℕ} (c : Finset ι → F) (e : I → Finset ι → F)
    (hc : c univ ≠ 0) (he : ∀ i S, Fintype.card ι < S.card + d → e i S = 0) :
    ∃ (A : Type u) (_ : Fintype A) (x : A → ι → Fin 8) (y : A → ι → BalancedTable (Fin 8))
      (M : Matrix A A F) (N : I → Matrix A A F) (r : ℕ),
      (∀ a b i, evalMultilinear c (fun j => decide (x a j ∈ (y b j).val)) =
        evalMultilinear (e i) (fun j => decide (x a j ∈ (y b j).val)) → M a b = N i a b) ∧
      (∀ i, (N i).rank ≤ r) ∧ ∀ k : ℕ, M.rank ≤ k * r → 2 ^ (d / 12) ≤ 18 * k := by
  classical
  obtain ⟨H, k, hk, hs, ht⟩ := exists_level_count ι (6 * (d / 12))
  exact gap_of_tree (a := d / 12) (b := 6) (p := 8) (@level H)
    (fun (i : Fin 8) (y : BalancedTable (Fin 8)) => decide (i ∈ y.val)) c e hc he
    (by decide) (by decide) (by omega) hk hs ht (exists_alternatingTree F H)

end Spaced

end Cslib.Communication.Lifting
