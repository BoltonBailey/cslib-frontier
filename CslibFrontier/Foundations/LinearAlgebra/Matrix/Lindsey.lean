/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lindsey's lemma over `𝔽₂`

Read an element `z` of `𝔽₂ = ZMod 2` as the sign `(-1) ^ z`. For a matrix `B` over `𝔽₂` with
rows indexed by `α` and columns by `β`, sets `P` and `Q` of vectors, and weights `g` and `h` of
absolute value at most one,

`(∑_{p ∈ P} ∑_{q ∈ Q} g(p) h(q) (-1)^{p ⬝ᵥ B q})² · 2^{rank B} ≤ |P| |Q| 2^{|α|} 2^{|β|}`

(`Matrix.sq_sum_bilinear_mul_two_pow_rank_le`). This is Lindsey's lemma: a bilinear form of large
rank is nearly balanced on every large combinatorial rectangle [Jukna, Ch. 14][Jukna2011]. For a
square `B` of full rank the sign matrix `(-1)^{p ⬝ᵥ B q}` is a Hadamard matrix, and the bound is
Lindsey's bound `|P| |Q| 2^{|α|}` on its sums over rectangles; the rank refines it.

The proof is Cauchy–Schwarz over `p`, character orthogonality
`∑_p (-1)^{p ⬝ᵥ v} = 2^{|α|} [v = 0]` (`Matrix.sum_neg_one_pow_val_dotProduct`), and the count
`|{q' : B q' = B q}| = 2^{|β| - rank B}` of a fibre of `B` (`Matrix.card_ker_mul_two_pow_rank`).

## Main results

* `ZMod.neg_one_pow_val_add`: the sign of a sum in `𝔽₂` is the product of the signs.
* `ZMod.neg_one_pow_val_sum`: the same for a finite sum.
* `Matrix.sum_neg_one_pow_val_dotProduct`: character orthogonality.
* `Matrix.sum_sq_sum_bilinear_le_l2`: the squared norm bound for real weights.
* `Matrix.card_ker_mul_two_pow_rank`: the kernel of a matrix over `𝔽₂` has `2^{|β| - rank}`
  elements.
* `Matrix.card_filter_forall_mulVec_eq_zero`: the `m`-row matrices killing a set of vectors are
  the `m`-tuples of rows orthogonal to it.
* `Matrix.sq_sum_bilinear_mul_two_pow_rank_le`: Lindsey's lemma.

## References

* [S. Jukna, *Extremal Combinatorics*, Ch. 14][Jukna2011]
-/

public section

/-- The sign of a sum in `𝔽₂` is the product of the signs. -/
theorem ZMod.neg_one_pow_val_add {R : Type*} [Ring R] (a b : ZMod 2) :
    (-1 : R) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val := by
  rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

/-- The sign of a sum in `𝔽₂` is the product of the signs. -/
theorem ZMod.neg_one_pow_val_sum {R : Type*} [CommRing R] {α : Type*} (s : Finset α)
    (a : α → ZMod 2) : (-1 : R) ^ (∑ i ∈ s, a i).val = ∏ i ∈ s, (-1 : R) ^ (a i).val :=
  Finset.cons_induction (by simp)
    (fun _ _ _ ih => by rw [Finset.sum_cons, Finset.prod_cons, ZMod.neg_one_pow_val_add, ih]) s

namespace Matrix

open Finset

variable {α β : Type*}

/-- **Character orthogonality over `𝔽₂`.** The signs `(-1)^{p ⬝ᵥ v}` cancel over all `p` unless
`v = 0`. -/
theorem sum_neg_one_pow_val_dotProduct [Fintype α] [DecidableEq α] (v : α → ZMod 2) :
    ∑ p : α → ZMod 2, (-1 : ℝ) ^ (p ⬝ᵥ v).val = if v = 0 then (2 : ℝ) ^ Fintype.card α else 0 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [ZMod.card]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    rw [ite_eq_right hv, show ∑ p : α → ZMod 2, (-1 : ℝ) ^ (p ⬝ᵥ v).val =
        ∏ j, ∑ x : ZMod 2, (-1 : ℝ) ^ (x * v j).val by
      simpa [dotProduct, ZMod.neg_one_pow_val_sum] using
        (Fintype.prod_sum fun j (x : ZMod 2) => (-1 : ℝ) ^ (x * v j).val).symm]
    exact prod_eq_zero (mem_univ i) <| by
      exact_mod_cast (by decide : ∀ z : ZMod 2, z ≠ 0 → ∑ x : ZMod 2, (-1 : ℤ) ^ (x * z).val = 0)
        (v i) hi

/-- All fibres of a linear map have the size of its kernel. -/
theorem card_filter_mulVec_eq [Fintype α] [Fintype β] [DecidableEq β] (B : Matrix α β (ZMod 2))
    (q : β → ZMod 2) :
    #{z : β → ZMod 2 | B *ᵥ z = B *ᵥ q} = #{z : β → ZMod 2 | B *ᵥ z = 0} :=
  AddMonoidHom.card_fiber_eq_of_mem_range B.mulVecLin ⟨q, rfl⟩ ⟨0, map_zero _⟩

/-- The kernel of a matrix over `𝔽₂` has `2^{|β| - rank B}` elements. -/
theorem card_ker_mul_two_pow_rank [Fintype α] [Fintype β] [DecidableEq β]
    (B : Matrix α β (ZMod 2)) :
    #{z : β → ZMod 2 | B *ᵥ z = 0} * 2 ^ B.rank = 2 ^ Fintype.card β := by
  let _ := Fintype.ofFinite (LinearMap.ker B.mulVecLin)
  have hker := (LinearMap.card_filter_eq_card_ker B.mulVecLin ⟨0, map_zero _⟩).trans <| by
    rw [LinearMap.card_ker_eq_pow_sub_finrank, finrank_range_mulVecLin, ZMod.card,
      Module.finrank_fintype_fun_eq_card]
  exact (congrArg (· * 2 ^ B.rank) hker).trans <| by
    rw [← pow_add, Nat.sub_add_cancel B.rank_le_card_width]

/-- The matrices with `m` rows that kill every vector of `S` are the tuples of rows orthogonal
to `S`. -/
theorem card_filter_forall_mulVec_eq_zero [Fintype β] [DecidableEq β] (S : Finset (β → ZMod 2))
    (m : ℕ) :
    #{M : Matrix (Fin m) β (ZMod 2) | ∀ x ∈ S, M *ᵥ x = 0} =
      #{r : β → ZMod 2 | ∀ x ∈ S, r ⬝ᵥ x = 0} ^ m := by
  rw [← Fintype.card_piFinset_const]
  refine congrArg Finset.card (Finset.ext fun M =>
    (mem_filter.trans (and_iff_right (mem_univ M))).trans (Iff.trans ?_ Fintype.mem_piFinset.symm))
  simpa [funext_iff, mulVec] using (⟨fun h i x hx => h x hx i, fun h x hx i => h i x hx⟩ :
    (∀ x ∈ S, ∀ i : Fin m, M i ⬝ᵥ x = 0) ↔ ∀ i : Fin m, ∀ x ∈ S, M i ⬝ᵥ x = 0)

/-- The squared norm of the bilinear sign transform is bounded by the squared norm of the
weights times the common fiber size of `B *ᵥ ·` and the number of row vectors. -/
theorem sum_sq_sum_bilinear_le_l2 [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (B : Matrix α β (ZMod 2)) (h : (β → ZMod 2) → ℝ) :
    (∑ p : α → ZMod 2, (∑ q, h q * (-1 : ℝ) ^ (p ⬝ᵥ B *ᵥ q).val) ^ 2) ≤
      (∑ q, h q ^ 2) * #{z : β → ZMod 2 | B *ᵥ z = 0} * (2 : ℝ) ^ Fintype.card α := by
  classical
  rw [show (∑ p : α → ZMod 2, (∑ q, h q * (-1 : ℝ) ^ (p ⬝ᵥ B *ᵥ q).val) ^ 2) =
      ∑ q, ∑ q', ∑ p, h q * h q' * (-1 : ℝ) ^ (p ⬝ᵥ (B *ᵥ q + B *ᵥ q')).val by
    sum_ring [dotProduct_add, ZMod.neg_one_pow_val_add],
    show (∑ q, h q ^ 2) * #{z : β → ZMod 2 | B *ᵥ z = 0} * (2 : ℝ) ^ Fintype.card α =
      ∑ q, ∑ q', if B *ᵥ q' = B *ᵥ q then h q ^ 2 * (2 : ℝ) ^ Fintype.card α else 0 by
    simp [← sum_filter, card_filter_mulVec_eq, sum_mul, mul_assoc, mul_left_comm]]
  simp only [← mul_sum, sum_neg_one_pow_val_dotProduct, add_eq_zero_iff_eq_neg,
    ZModModule.neg_eq_self, mul_ite, mul_zero]
  refine le_of_mul_le_mul_left ?_ two_pos
  nth_rw 2 [two_mul]
  nth_rw 3 [sum_comm]
  simp only [mul_sum, ← sum_add_distrib, mul_ite, mul_zero]
  refine sum_le_sum fun q _ => sum_le_sum fun q' _ => ?_
  by_cases hq : B *ᵥ q = B *ᵥ q'
  · simp only [hq, eq_self, ↓reduceIte]
    nlinarith [sq_nonneg (h q - h q'), pow_nonneg (zero_le_two (α := ℝ)) (Fintype.card α)]
  · simp [hq, Ne.symm hq]

/-- **Lindsey's lemma over `𝔽₂`.** For a matrix `B` over `𝔽₂`, sets `P` and `Q` of vectors, and
weights `g` and `h` of absolute value at most one,
`(∑_{p ∈ P} ∑_{q ∈ Q} g(p) h(q) (-1)^{p ⬝ᵥ B q})² · 2^{rank B} ≤ |P| |Q| 2^{|α|} 2^{|β|}`. -/
theorem sq_sum_bilinear_mul_two_pow_rank_le [Fintype α] [Fintype β]
    (B : Matrix α β (ZMod 2)) (P : Finset (α → ZMod 2))
    (Q : Finset (β → ZMod 2)) (g : (α → ZMod 2) → ℝ) (h : (β → ZMod 2) → ℝ)
    (hg : ∀ p, |g p| ≤ 1) (hh : ∀ q, |h q| ≤ 1) :
    (∑ p ∈ P, ∑ q ∈ Q, g p * h q * (-1) ^ (p ⬝ᵥ B *ᵥ q).val) ^ 2 * 2 ^ B.rank ≤
      #P * #Q * 2 ^ Fintype.card α * 2 ^ Fintype.card β := by
  classical
  let w (q : β → ZMod 2) : ℝ := if q ∈ Q then h q else 0
  let H (p : α → ZMod 2) : ℝ := ∑ q, w q * (-1) ^ (p ⬝ᵥ B *ᵥ q).val
  rw [show ∑ p ∈ P, ∑ q ∈ Q, g p * h q * (-1 : ℝ) ^ (p ⬝ᵥ B *ᵥ q).val = ∑ p ∈ P, g p * H p from
    sum_congr rfl fun p _ => by simp [H, w, ite_mul, mul_sum, mul_assoc],
    ← show (#{z : β → ZMod 2 | B *ᵥ z = 0} : ℝ) * 2 ^ B.rank = 2 ^ Fintype.card β by
      exact_mod_cast card_ker_mul_two_pow_rank B]
  refine (mul_le_mul_of_nonneg_right ((sum_mul_sq_le_sq_mul_sq P g H).trans
    (c := (#P : ℝ) * (#Q * #{z : β → ZMod 2 | B *ᵥ z = 0} * 2 ^ Fintype.card α)) ?_)
    (by positivity)).trans_eq (by ring)
  gcongr
  · simpa using sum_le_sum fun p (_ : p ∈ P) => (sq_le_one_iff_abs_le_one _).2 (hg p)
  · refine (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans
      ((sum_sq_sum_bilinear_le_l2 B w).trans ?_)
    gcongr
    simpa [w, ite_pow] using sum_le_sum fun q (_ : q ∈ Q) => (sq_le_one_iff_abs_le_one _).2 (hh q)

end Matrix
