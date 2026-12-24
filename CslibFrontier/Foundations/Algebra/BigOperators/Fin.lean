/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Algebra/BigOperators/Fin.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel

/-!
# Truncation, telescoping and summation by parts for finite sums

A finite-vector sum agrees with a shorter range sum when all omitted summands vanish.
`Finset.sum_range_mul_blocks` splits a range into consecutive blocks, and
`Finset.sum_range_mul_div` sums a function that is constant on each block.
`Finset.two_mul_sum_range_natCast_succ` computes the sum of the first positive integers
without division. `Fin.sum_filter_lt_eq_sum_fin`, `Fin.sum_ite_lt_eq_sum_fin`, and
`Fin.card_filter_lt` reindex prefix subsets `{s : Fin n | s.val < m}` onto `Fin m`.
`Cslib.ForMathlib.Fin.sum_le_of_add_le_shift` bounds a sum of costs, each paid by the growth
of a bounded potential over a fixed shift.
`sum_univ_adjacent_differences` telescopes differences along a sequence of indexed pairs.
`sum_univ_smul_by_parts_prefix` and `sum_univ_smul_by_parts_tail` express summation by parts
using cumulative sums from the left or from the right.
-/

public section

open Finset

/-- Split a range of length `m * n` into `m` consecutive blocks of length `n`. -/
theorem Finset.sum_range_mul_blocks {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m n : ℕ) :
    ∑ k ∈ range (m * n), f k = ∑ j ∈ range m, ∑ r : Fin n, f (j * n + r.val) := by
  rw [← Fin.sum_univ_eq_sum_range f, ← Fin.sum_univ_eq_sum_range, ← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv finProdFinEquiv _ _ fun p => by
    rw [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]).symm

/-- Summing a function of the quotient by `n` over `m` blocks counts each value `n` times. -/
theorem Finset.sum_range_mul_div {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m n : ℕ) :
    ∑ k ∈ range (n * m), f (k / n) = n • ∑ j ∈ range m, f j := by
  rw [Nat.mul_comm n m, sum_range_mul_blocks, ← Finset.sum_nsmul]
  refine sum_congr rfl fun j _ => ?_
  calc
    _ = ∑ _ : Fin n, f j := sum_congr rfl fun r _ => by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt r.isLt),
        Nat.div_eq_of_lt r.isLt, Nat.zero_add]
    _ = _ := by simp

/-- Twice the sum of the positive integers from `1` through `n`, cast into a semiring. -/
theorem Finset.two_mul_sum_range_natCast_succ {R : Type*} [Semiring R] (n : ℕ) :
    2 * (∑ i ∈ range n, ((i : R) + 1)) = (n : R) * (n + 1) := by
  have h := sum_range_id_mul_two (n + 1)
  rw [sum_range_succ' (fun i => i), add_zero, Nat.add_sub_cancel] at h
  have hcast := congrArg (fun k : ℕ => (k : R))
    ((Nat.mul_comm 2 _).trans (h.trans (Nat.mul_comm _ _)))
  push_cast at hcast
  exact hcast

namespace Fin

/-- Reindex a sum over `{s : Fin n | s.val < m}` (`m ≤ n`) as a sum over `Fin m`. -/
theorem sum_filter_lt_eq_sum_fin {M : Type*} [AddCommMonoid M] {m n : ℕ} (hm : m ≤ n)
    (f : Fin n → M) :
    ∑ s ∈ univ.filter (fun s : Fin n => (s : ℕ) < m), f s =
      ∑ r : Fin m, f ⟨r.val, r.isLt.trans_le hm⟩ :=
  (sum_bij (fun (r : Fin m) _ => ⟨r.val, r.isLt.trans_le hm⟩)
    (fun r _ => mem_filter.mpr ⟨mem_univ _, r.isLt⟩)
    (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
    (fun s hs => ⟨⟨s.val, (mem_filter.mp hs).2⟩, mem_univ _, rfl⟩)
    (fun _ _ => rfl)).symm

/-- Reindex a sum over `s : Fin n` guarded by `s.val < m` (`m ≤ n`) as a sum over `Fin m`. -/
theorem sum_ite_lt_eq_sum_fin {M : Type*} [AddCommMonoid M] {m n : ℕ} (hm : m ≤ n)
    (f : Fin n → M) :
    ∑ s : Fin n, (if (s : ℕ) < m then f s else 0) =
      ∑ r : Fin m, f ⟨r.val, r.isLt.trans_le hm⟩ := by
  rw [← sum_filter, sum_filter_lt_eq_sum_fin hm f]

/-- The number of `s : Fin n` with `s.val < m` (`m ≤ n`) is `m`. -/
theorem card_filter_lt {m n : ℕ} (hm : m ≤ n) :
    (univ.filter fun s : Fin n => (s : ℕ) < m).card = m := by
  simpa [sum_const] using sum_filter_lt_eq_sum_fin hm (fun _ : Fin n => (1 : ℕ))

/-- A sum over `Fin n` of a function vanishing from `k` on is a sum over `range k`. -/
theorem sum_eq_sum_range_of_eq_zero {M : Type*} [AddCommMonoid M] {n k : ℕ} (hk : k ≤ n)
    (f : ℕ → M) (hf : ∀ j, k ≤ j → f j = 0) :
    ∑ j : Fin n, f j = ∑ j ∈ range k, f j := by
  rw [Fin.sum_univ_eq_sum_range f n, ← Finset.sum_range_add_sum_Ico _ hk,
    Finset.sum_eq_zero (s := Ico k n) fun j hj => hf j (Finset.mem_Ico.1 hj).1, add_zero]

/-- The differences within indexed pairs and across consecutive pairs telescope
to the difference from the first entry to the last exit. -/
theorem sum_univ_adjacent_differences {M : Type*} [AddCommGroup M] {n : ℕ}
    (entry exit : Fin (n + 1) → M) :
    (∑ i, (exit i - entry i)) + ∑ i : Fin n, (entry i.succ - exit i.castSucc) =
      exit (Fin.last n) - entry 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Fin.sum_univ_castSucc exit, Fin.sum_univ_succ entry]
  abel

/-- A weighted sum of within-round potential drops from `a` to `b` is bounded by the
endpoint difference in weighted slack plus the inter-round drift. The `hslack` condition
compares weights at the same potential and holds automatically for constant weights. -/
theorem sum_range_mul_sub_le_of_adjacent {R : Type*} [Ring R] [LinearOrder R]
    [IsOrderedAddMonoid R] (w a b drift : ℕ → R) (D : R) (T : ℕ)
    (hslack : ∀ t < T, w t * (D - a (t + 1)) ≤ w (t + 1) * (D - a (t + 1)))
    (hdrift : ∀ t < T, w t * (a (t + 1) - b t) ≤ drift t) :
    ∑ t ∈ range (T + 1), w t * (a t - b t) ≤
      w T * (D - b T) - w 0 * (D - a 0) + ∑ t ∈ range T, drift t := by
  let entry (i : Fin (T + 1)) := w i * (D - a i)
  let exit (i : Fin (T + 1)) := w i * (D - b i)
  have hwithin (i : Fin (T + 1)) : exit i - entry i = w i * (a i - b i) := by
    simp only [entry, exit, ← mul_sub, sub_sub_sub_cancel_left]
  have hbetween (i : Fin T) : exit i.castSucc - entry i.succ ≤ drift i := by
    calc
      exit i.castSucc - entry i.succ ≤ w i * (D - b i) - w i * (D - a (i + 1)) :=
        sub_le_sub_left (hslack i i.isLt) _
      _ = w i * (a (i + 1) - b i) := by rw [← mul_sub, sub_sub_sub_cancel_left]
      _ ≤ drift i := hdrift i i.isLt
  have htel := sum_univ_adjacent_differences entry exit
  simp only [hwithin] at htel
  rw [← Fin.sum_univ_eq_sum_range _ (T + 1), ← Fin.sum_univ_eq_sum_range _ T]
  change _ ≤ exit (Fin.last T) - entry 0 + _
  rw [← htel, add_assoc, le_add_iff_nonneg_right, ← Finset.sum_add_distrib]
  exact Finset.sum_nonneg fun i _ => by
    rw [sub_add_eq_add_sub, sub_nonneg]
    exact (sub_le_iff_le_add.mp (hbetween i)).trans_eq (add_comm _ _)

/-- Summation by parts on a finite vector using prefix sums and successive differences. -/
theorem sum_univ_smul_by_parts_prefix {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {n : ℕ} (a : Fin (n + 1) → R) (b : Fin (n + 1) → M) :
    ∑ i, a i • b i =
      (∑ i, a i) • b (Fin.last n) +
        ∑ i : Fin n, (∑ j ∈ Iic i.castSucc, a j) • (b i.castSucc - b i.succ) := by
  let f (i : ℕ) := a (Fin.ofNat (n + 1) i)
  let g (i : ℕ) := b (Fin.ofNat (n + 1) i)
  have hofNat (i : Fin (n + 1)) : Fin.ofNat (n + 1) i.val = i :=
    Fin.natCast_eq_mk i.isLt
  have hprefix (k : Fin (n + 1)) :
      (∑ i ∈ range (k.val + 1), f i) = ∑ i ∈ Iic k, a i := by
    rw [Nat.range_succ_eq_Iic, ← map_valEmbedding_Iic, sum_map]
    exact sum_congr rfl fun i _ => congrArg a (hofNat i)
  have htotal : ∑ i ∈ range (n + 1), f i = ∑ i, a i := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [f, hofNat]
  have hlast : g n = b (Fin.last n) := congrArg b (hofNat (Fin.last n))
  calc
    ∑ i, a i • b i = ∑ i ∈ range (n + 1), f i • g i := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp only [f, g, hofNat]
    _ = _ := by
      rw [sum_range_by_parts' f g, Nat.add_sub_cancel, htotal, hlast, sub_eq_add_neg,
        ← sum_neg_distrib, ← Fin.sum_univ_eq_sum_range _ n]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      have hi := hprefix i.castSucc
      simp only [Fin.val_castSucc] at hi
      rw [hi]
      simp only [g, show Fin.ofNat (n + 1) i.val = i.castSucc from hofNat i.castSucc,
        show Fin.ofNat (n + 1) (i.val + 1) = i.succ from hofNat i.succ, ← smul_neg, neg_sub]

/-- Summation by parts on a finite vector using tail sums and successive differences. -/
theorem sum_univ_smul_by_parts_tail {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {n : ℕ} (a : Fin (n + 1) → R) (b : Fin (n + 1) → M) :
    ∑ i, a i • b i =
      (∑ i, a i) • b 0 +
        ∑ i : Fin n, (∑ j ∈ Ici i.succ, a j) • (b i.succ - b i.castSucc) := by
  have h := sum_univ_smul_by_parts_prefix (a ∘ revPerm) (b ∘ revPerm)
  have hs : (∑ i : Fin (n + 1), a i.rev • b i.rev) = ∑ i, a i • b i :=
    Equiv.sum_comp revPerm (fun i => a i • b i)
  have htotal : (∑ i : Fin (n + 1), a i.rev) = ∑ i, a i := Equiv.sum_comp revPerm a
  have htail (i : Fin n) :
      (∑ j ∈ Iic i.castSucc, a j.rev) = ∑ j ∈ Ici i.rev.succ, a j := by
    rw [← rev_castSucc, ← map_revPerm_Iic i.castSucc, Finset.sum_map]
    rfl
  simp only [Function.comp_apply, show ∀ i : Fin (n + 1), revPerm i = i.rev from fun _ => rfl,
    hs, htotal, rev_last, htail, rev_castSucc, rev_succ] at h
  exact h.trans (congrArg ((∑ i, a i) • b 0 + ·)
    (Equiv.sum_comp revPerm fun i => (∑ j ∈ Ici i.succ, a j) • (b i.succ - b i.castSucc)))

end Fin

namespace Cslib.ForMathlib.Fin

/-- Amortized bound for a sum of costs paid by a bounded potential. If for each `i < N` the
cost at `i`, plus the potential at `i`, is at most the potential `K` steps later plus `a`, and
`B` bounds the potential at the `K` indices from `N`, the first `N` costs total at most
`K * B + a * N`. -/
theorem sum_le_of_add_le_shift (f cost : ℕ → ℕ) {B K a : ℕ} (N : ℕ)
    (hB : ∀ i < K, f (N + i) ≤ B) (h : ∀ i < N, cost i + f i ≤ f (i + K) + a) :
    ∑ i : Fin N, cost i ≤ K * B + a * N := by
  rw [Fin.sum_univ_eq_sum_range cost]
  have hsum := Finset.sum_le_sum (s := range N) fun i hi => h i (mem_range.mp hi)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    Nat.add_comm _ K, Nat.mul_comm N] at hsum
  have hsplit := Finset.sum_range_add f K N
  rw [Nat.add_comm K N, Finset.sum_range_add] at hsplit
  have htail := Finset.sum_le_card_nsmul (range K) (fun i => f (N + i)) B fun i hi =>
    hB i (mem_range.mp hi)
  rw [Finset.card_range, smul_eq_mul] at htail
  omega

end Cslib.ForMathlib.Fin
