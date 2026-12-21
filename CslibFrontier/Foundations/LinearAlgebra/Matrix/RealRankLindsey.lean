/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Lindsey
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Positivity

/-!
# Real-rank Lindsey lemma over `𝔽₂`

Strengthens Lindsey's character-sum bound (`CslibFrontier.Foundations.LinearAlgebra.Matrix.Lindsey`)
from combinatorial rectangles to real-weighted `ℓ²` vectors and arbitrary real matrices of low
rank: an orthonormal basis of the column space decomposes any `M : Matrix (α → ZMod 2)
(β → ZMod 2) ℝ` into `M.rank` orthogonal rank-one pieces whose squared Frobenius norms sum to
`∑ p, ∑ q, M p q ^ 2`.

## Main results

* `Cslib.ForMathlib.Matrix.sq_sum_bilinear_mul_two_pow_rank_le_l2`: `ℓ²`-weighted Lindsey's lemma
  over `𝔽₂`.
* `Cslib.ForMathlib.Matrix.sq_sum_matrix_bilinear_mul_two_pow_rank_le`: real-rank Lindsey's lemma
  over `𝔽₂`.

## References

* [S. Jukna, *Extremal Combinatorics*, Ch. 14][Jukna2011]
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix Finset

variable {α β : Type*}

/-- **`ℓ²`-weighted Lindsey's lemma over `𝔽₂`.** For any matrix `B : Matrix α β (ZMod 2)` and real
weight vectors `g` and `h`,
`(∑_{p, q} g(p) h(q) (-1)^{p ⬝ᵥ B q})² · 2^{rank B} ≤ (∑_p g(p)²) (∑_q h(q)²) 2^{|α|} 2^{|β|}`. -/
theorem sq_sum_bilinear_mul_two_pow_rank_le_l2 [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (B : Matrix α β (ZMod 2)) (g : (α → ZMod 2) → ℝ) (h : (β → ZMod 2) → ℝ) :
    (∑ p, ∑ q, g p * h q * (-1 : ℝ) ^ (p ⬝ᵥ B *ᵥ q).val) ^ 2 * 2 ^ B.rank ≤
      (∑ p, g p ^ 2) * (∑ q, h q ^ 2) * 2 ^ Fintype.card α * 2 ^ Fintype.card β := by
  classical
  set H : (α → ZMod 2) → ℝ := fun p => ∑ q, h q * (-1 : ℝ) ^ (p ⬝ᵥ B *ᵥ q).val
  have hsum : ∑ p, ∑ q, g p * h q * (-1 : ℝ) ^ (p ⬝ᵥ B *ᵥ q).val = ∑ p, g p * H p :=
    Fintype.sum_congr _ _ fun p => by simp only [H, Finset.mul_sum, mul_assoc]
  have hK : (#{z : β → ZMod 2 | B *ᵥ z = 0} : ℝ) * 2 ^ B.rank = 2 ^ Fintype.card β := by
    exact_mod_cast card_ker_mul_two_pow_rank B
  rw [hsum]
  calc (∑ p, g p * H p) ^ 2 * 2 ^ B.rank
      ≤ (∑ p, g p ^ 2) * ((∑ q, h q ^ 2) * #{z : β → ZMod 2 | B *ᵥ z = 0} *
          (2 : ℝ) ^ Fintype.card α) * 2 ^ B.rank :=
        mul_le_mul_of_nonneg_right
          ((Finset.sum_mul_sq_le_sq_mul_sq univ g H).trans
            (mul_le_mul_of_nonneg_left (sum_sq_sum_bilinear_le_l2 B h)
              (Finset.sum_nonneg fun p _ => sq_nonneg (g p))))
          (by positivity)
    _ = (∑ p, g p ^ 2) * (∑ q, h q ^ 2) * 2 ^ Fintype.card α *
          (#{z : β → ZMod 2 | B *ᵥ z = 0} * 2 ^ B.rank) := by ring
    _ = _ := by rw [hK]

/-- **Real-rank Lindsey's lemma over `𝔽₂`.** For any matrix `B : Matrix α β (ZMod 2)`, any real
matrix `M : Matrix (α → ZMod 2) (β → ZMod 2) ℝ`, and any weights `|g(p)| ≤ 1`, `|h(q)| ≤ 1`,
`(∑_{p, q} M_{p, q} g(p) h(q) (-1)^{p ⬝ᵥ B q})² · 2^{rank B} ≤ rank M · ‖M‖_F² · 2^{|α|} 2^{|β|}`.
-/
theorem sq_sum_matrix_bilinear_mul_two_pow_rank_le [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (B : Matrix α β (ZMod 2)) (M : Matrix (α → ZMod 2) (β → ZMod 2) ℝ)
    (g : (α → ZMod 2) → ℝ) (h : (β → ZMod 2) → ℝ)
    (hg : ∀ p, |g p| ≤ 1) (hh : ∀ q, |h q| ≤ 1) :
    (∑ p, ∑ q, M p q * g p * h q * (-1 : ℝ) ^ (p ⬝ᵥ B *ᵥ q).val) ^ 2 * 2 ^ B.rank ≤
      M.rank * (∑ p, ∑ q, M p q ^ 2) * 2 ^ Fintype.card α * 2 ^ Fintype.card β := by
  classical
  set M' := Matrix.diagonal g * M * Matrix.diagonal h
  have hM'_apply (p : α → ZMod 2) (q : β → ZMod 2) : M' p q = M p q * g p * h q := by
    simp only [M', mul_diagonal, diagonal_mul]; ring
  have hrank : M'.rank ≤ M.rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  have hnorm : ∑ p, ∑ q, M' p q ^ 2 ≤ ∑ p, ∑ q, M p q ^ 2 :=
    Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => sq_le_sq.2 <| by
      simpa [hM'_apply, abs_mul] using mul_le_mul
        (mul_le_mul_of_nonneg_left (hg p) (abs_nonneg _)) (hh q) (abs_nonneg _) (by positivity)
  let e : ((α → ZMod 2) → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (α → ZMod 2) :=
    (WithLp.linearEquiv 2 ℝ _).symm
  let W : Submodule ℝ (EuclideanSpace ℝ (α → ZMod 2)) :=
    (LinearMap.range M'.mulVecLin).map e.toLinearMap
  let b : OrthonormalBasis (Fin M'.rank) ℝ W :=
    (stdOrthonormalBasis ℝ W).reindex <| finCongr <| by
      rw [LinearEquiv.finrank_map_eq, finrank_range_mulVecLin]
  let w (q : β → ZMod 2) : W :=
    ⟨e (M'.col q), ⟨M'.col q, ⟨Pi.single q 1, by simp⟩, rfl⟩⟩
  let u (k : Fin M'.rank) (p : α → ZMod 2) : ℝ := (b k).val p
  let c (k : Fin M'.rank) (q : β → ZMod 2) : ℝ := @inner ℝ W _ (b k) (w q)
  have hu_norm (k) : ∑ p, u k p ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq (b k).val, show ‖(b k).val‖ = 1 from b.orthonormal.1 k,
      one_pow]
  have hM'_eq (p q) : M' p q = ∑ k, u k p * c k q := by
    simpa [w, u, c, e, mul_comm] using (congrArg (fun x : W => x.val p) (b.sum_repr' (w q))).symm
  have hpyth : ∑ k, ∑ q, c k q ^ 2 = ∑ p, ∑ q, M' p q ^ 2 := by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun p q => M' p q ^ 2)]
    exact Fintype.sum_congr _ _ fun q =>
      (b.sum_sq_inner_right (w q)).trans (EuclideanSpace.real_norm_sq_eq (w q).val)
  let S (k) : ℝ := ∑ p, ∑ q, u k p * c k q * (-1 : ℝ) ^ (p ⬝ᵥ B *ᵥ q).val
  have hsum : ∑ p, ∑ q, M' p q * (-1 : ℝ) ^ (p ⬝ᵥ B *ᵥ q).val = ∑ k, S k := by
    simp_rw [hM'_eq, Finset.sum_mul]
    exact (Fintype.sum_congr _ _ fun _ => Finset.sum_comm).trans Finset.sum_comm
  simp_rw [← hM'_apply, hsum]
  calc (∑ k, S k) ^ 2 * 2 ^ B.rank
      ≤ M'.rank * ∑ k, S k ^ 2 * 2 ^ B.rank := by
        rw [← Finset.sum_mul, ← mul_assoc]
        simpa [Fintype.card_fin] using
          mul_le_mul_of_nonneg_right (sq_sum_le_card_mul_sum_sq (s := univ) (f := S))
            (by positivity : (0 : ℝ) ≤ 2 ^ B.rank)
    _ ≤ M'.rank * ∑ k, (∑ p, u k p ^ 2) * (∑ q, c k q ^ 2) *
          2 ^ Fintype.card α * 2 ^ Fintype.card β :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun k _ => sq_sum_bilinear_mul_two_pow_rank_le_l2 B (u k) (c k))
          (Nat.cast_nonneg _)
    _ = M'.rank * (∑ p, ∑ q, M' p q ^ 2) * 2 ^ Fintype.card α * 2 ^ Fintype.card β := by
        simp only [hu_norm, one_mul, ← Finset.sum_mul, hpyth]
        ring
    _ ≤ M.rank * (∑ p, ∑ q, M p q ^ 2) * 2 ^ Fintype.card α * 2 ^ Fintype.card β := by gcongr

end Cslib.ForMathlib.Matrix
