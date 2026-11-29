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
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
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

namespace Matrix

open Finset

variable {α β : Type*}

/-- **Character orthogonality over `𝔽₂`.** The signs `(-1)^{p ⬝ᵥ v}` cancel over all `p` unless
`v = 0`. -/
theorem sum_neg_one_pow_val_dotProduct [Fintype α] [DecidableEq α] (v : α → ZMod 2) :
    ∑ p : α → ZMod 2, (-1 : ℝ) ^ (p ⬝ᵥ v).val = if v = 0 then (2 : ℝ) ^ Fintype.card α else 0 := by
  split_ifs with hv
  · subst hv
    simp [ZMod.card]
  · obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv
    have hvi : v i = 1 := by
      revert hi
      generalize v i = z
      decide +revert
    -- Flipping the coordinate `i` negates every sign.
    set S := ∑ p : α → ZMod 2, (-1 : ℝ) ^ (p ⬝ᵥ v).val
    have hS : S = -S := by
      calc S = ∑ p : α → ZMod 2, (-1 : ℝ) ^ ((p + Pi.single i 1) ⬝ᵥ v).val :=
            (Fintype.sum_equiv (Equiv.addRight (Pi.single i 1)) _ _ fun _ => rfl).symm
        _ = ∑ p : α → ZMod 2, -(-1 : ℝ) ^ (p ⬝ᵥ v).val := Fintype.sum_congr _ _ fun p => by
            rw [add_dotProduct, single_dotProduct, hvi, one_mul, ZMod.neg_one_pow_val_add,
              show (1 : ZMod 2).val = 1 from rfl, pow_one, mul_neg_one]
        _ = -S := by rw [Finset.sum_neg_distrib]
    linarith

/-- All fibres of a linear map have the size of its kernel. -/
theorem card_filter_mulVec_eq [Fintype α] [Fintype β] [DecidableEq β] (B : Matrix α β (ZMod 2))
    (q : β → ZMod 2) :
    #{z : β → ZMod 2 | B *ᵥ z = B *ᵥ q} = #{z : β → ZMod 2 | B *ᵥ z = 0} :=
  Finset.card_bij' (fun z _ => z - q) (fun z _ => z + q)
    (fun _ hz => by simp_all [mulVec_sub])
    (fun _ hz => by simp_all [mulVec_add])
    (fun _ _ => by simp) fun _ _ => by simp

/-- The kernel of a matrix over `𝔽₂` has `2^{|β| - rank B}` elements. -/
theorem card_ker_mul_two_pow_rank [Fintype α] [Fintype β] [DecidableEq β]
    (B : Matrix α β (ZMod 2)) :
    #{z : β → ZMod 2 | B *ᵥ z = 0} * 2 ^ B.rank = 2 ^ Fintype.card β := by
  classical
  have hker : #{z : β → ZMod 2 | B *ᵥ z = 0} = Fintype.card (LinearMap.ker B.mulVecLin) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp)
  have hrn := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  rw [hker, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, ← finrank_range_mulVecLin,
    ← pow_add, ← hrn, add_comm]

/-- The matrices with `m` rows that kill every vector of `S` are the tuples of rows orthogonal
to `S`. -/
theorem card_filter_forall_mulVec_eq_zero [Fintype β] [DecidableEq β] (S : Finset (β → ZMod 2))
    (m : ℕ) :
    #{M : Matrix (Fin m) β (ZMod 2) | ∀ x ∈ S, M *ᵥ x = 0} =
      #{r : β → ZMod 2 | ∀ x ∈ S, r ⬝ᵥ x = 0} ^ m := by
  classical
  rw [← Fintype.card_piFinset_const]
  congr 1
  ext M
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => Fintype.mem_piFinset.2 fun i =>
      mem_filter.2 ⟨mem_univ _, fun x hx => congr_fun (h x hx) i⟩,
    fun h x hx => funext fun i => (mem_filter.1 (Fintype.mem_piFinset.1 h i)).2 x hx⟩

/-- Cauchy–Schwarz bound for a subset `P` when `|g p| ≤ 1`. -/
private theorem sq_sum_mul_le_card_mul_sum_sq [Fintype α] (P : Finset α) (g H : α → ℝ)
    (hg : ∀ p, |g p| ≤ 1) :
    (∑ p ∈ P, g p * H p) ^ 2 ≤ #P * ∑ p, H p ^ 2 := by
  classical
  -- Cauchy–Schwarz over `p`.
  have hg2 : ∑ p ∈ P, g p ^ 2 ≤ #P :=
    calc ∑ p ∈ P, g p ^ 2
        ≤ ∑ _p ∈ P, (1 : ℝ) := sum_le_sum fun p _ => (sq_le_one_iff_abs_le_one _).mpr (hg p)
      _ = #P := by simp
  calc (∑ p ∈ P, g p * H p) ^ 2
      ≤ (∑ p ∈ P, g p ^ 2) * ∑ p ∈ P, H p ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq P g H
    _ ≤ #P * ∑ p, H p ^ 2 :=
      mul_le_mul hg2
        (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ P) fun _ _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

/-- Expanding the squared inner sum over all `p : α → ZMod 2` leaves only pairs `(q, q')` in the
same fibre of `B *ᵥ ·`. -/
private theorem sum_sq_sum_bilinear_eq [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (B : Matrix α β (ZMod 2)) (h : (β → ZMod 2) → ℝ) :
    (∑ p : α → ZMod 2, (∑ q, h q * (-1 : ℝ) ^ (p ⬝ᵥ B *ᵥ q).val) ^ 2) =
      ∑ q, ∑ q', h q * h q' *
        (if B *ᵥ q' = B *ᵥ q then (2 : ℝ) ^ Fintype.card α else 0) := by
  -- Expanding the square and summing over `p` first.
  calc ∑ p : α → ZMod 2, (∑ q, h q * (-1 : ℝ) ^ (p ⬝ᵥ B *ᵥ q).val) ^ 2
      = ∑ p, ∑ q, ∑ q', h q * h q' * (-1 : ℝ) ^ (p ⬝ᵥ (B *ᵥ q + B *ᵥ q')).val :=
        Fintype.sum_congr _ _ fun _ => by
          simp only [sq, Finset.sum_mul_sum, dotProduct_add, ZMod.neg_one_pow_val_add]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ q, ∑ q', ∑ p, h q * h q' * (-1 : ℝ) ^ (p ⬝ᵥ (B *ᵥ q + B *ᵥ q')).val := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
        rw [← Finset.mul_sum, sum_neg_one_pow_val_dotProduct]
        congr 1
        exact if_congr (by rw [add_eq_zero_iff_eq_neg, ZModModule.neg_eq_self, eq_comm]) rfl rfl

/-- The squared norm of the bilinear sign transform is bounded by the squared norm of the
weights times the common fiber size of `B *ᵥ ·` and the number of row vectors. -/
theorem sum_sq_sum_bilinear_le_l2 [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (B : Matrix α β (ZMod 2)) (h : (β → ZMod 2) → ℝ) :
    (∑ p : α → ZMod 2, (∑ q, h q * (-1 : ℝ) ^ (p ⬝ᵥ B *ᵥ q).val) ^ 2) ≤
      (∑ q, h q ^ 2) * #{z : β → ZMod 2 | B *ᵥ z = 0} * (2 : ℝ) ^ Fintype.card α := by
  classical
  let I (q q' : β → ZMod 2) : ℝ :=
    if B *ᵥ q' = B *ᵥ q then 2 ^ Fintype.card α else 0
  have hrow (q) : ∑ q', I q q' = #{z : β → ZMod 2 | B *ᵥ z = 0} * (2 : ℝ) ^ Fintype.card α := by
    dsimp only [I]
    rw [← sum_filter, sum_const, nsmul_eq_mul, card_filter_mulVec_eq B q]
  have hswap : ∑ q, ∑ q', h q' ^ 2 * I q q' = ∑ q, ∑ q', h q ^ 2 * I q q' := by
    rw [sum_comm]; simp only [I, eq_comm]
  rw [sum_sq_sum_bilinear_eq B h]
  change ∑ q, ∑ q', h q * h q' * I q q' ≤ _
  have h2 : 2 * ∑ q, ∑ q', h q * h q' * I q q' ≤
      ∑ q, ∑ q', h q ^ 2 * I q q' + ∑ q, ∑ q', h q' ^ 2 * I q q' := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    gcongr with q _ q' _
    have hI : 0 ≤ I q q' := by simp only [I]; split_ifs <;> positivity
    linarith [mul_nonneg (sq_nonneg (h q - h q')) hI]
  simp only [hswap, ← Finset.mul_sum, hrow, ← Finset.sum_mul] at h2
  linarith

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
  set H : (α → ZMod 2) → ℝ := fun p => ∑ q ∈ Q, h q * (-1) ^ (p ⬝ᵥ B *ᵥ q).val
  set K := #{z : β → ZMod 2 | B *ᵥ z = 0}
  let w (q : β → ZMod 2) : ℝ := if q ∈ Q then h q else 0
  have hH (p : α → ZMod 2) : ∑ q, w q * (-1 : ℝ) ^ (p ⬝ᵥ B *ᵥ q).val = H p := by
    simp only [w, H, ite_mul, zero_mul, sum_ite_mem, univ_inter]
  have hw : ∑ q, w q ^ 2 ≤ (#Q : ℝ) := by
    simp only [w, ite_pow, zero_pow two_ne_zero, sum_ite_mem, univ_inter]
    calc
      _ ≤ ∑ _q ∈ Q, (1 : ℝ) := sum_le_sum fun q _ => (sq_le_one_iff_abs_le_one _).mpr (hh q)
      _ = _ := by simp
  have hfibre : ∑ p, H p ^ 2 ≤ #Q * K * (2 : ℝ) ^ Fintype.card α := by
    have hnorm := sum_sq_sum_bilinear_le_l2 B w
    simp only [hH] at hnorm
    exact hnorm.trans (by gcongr)
  have hK : (K : ℝ) * 2 ^ B.rank = 2 ^ Fintype.card β := by
    exact_mod_cast card_ker_mul_two_pow_rank B
  have hsum : ∑ p ∈ P, ∑ q ∈ Q, g p * h q * (-1 : ℝ) ^ (p ⬝ᵥ B *ᵥ q).val =
      ∑ p ∈ P, g p * H p :=
    Finset.sum_congr rfl fun _ _ => by simp only [H, Finset.mul_sum, mul_assoc]
  rw [hsum]
  calc (∑ p ∈ P, g p * H p) ^ 2 * 2 ^ B.rank
      ≤ #P * (#Q * K * (2 : ℝ) ^ Fintype.card α) * 2 ^ B.rank :=
        mul_le_mul_of_nonneg_right ((sq_sum_mul_le_card_mul_sum_sq P g H hg).trans
          (mul_le_mul_of_nonneg_left hfibre (Nat.cast_nonneg _))) (by positivity)
    _ = #P * #Q * 2 ^ Fintype.card α * ((K : ℝ) * 2 ^ B.rank) := by ring
    _ = _ := by rw [hK]

end Matrix
