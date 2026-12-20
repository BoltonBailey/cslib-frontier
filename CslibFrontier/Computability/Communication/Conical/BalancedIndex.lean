/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Conical.Basic
public import Mathlib.Data.Set.PowersetCard
import CslibFrontier.Computability.Communication.Conical.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The balanced index gadget

One player chooses an address and the other chooses a subset of exactly half the
addresses. Each column of the sign matrix sums to zero. By permutation symmetry
any two distinct rows have normalized inner product `-1 / (q - 1)`.

## Main results

* `mixing_balancedIndex` verifies the two balance conditions and both operator
  inequalities for the conical lifting argument for even `q`, positive `m` and `m⁴ ≤ q - 1`.
-/

public section

namespace Cslib.Communication.Conical

open Finset
open scoped BigOperators

/-- Index on `q` addresses, with the table encoded by its `⌊q / 2⌋` positions set to true. -/
@[expose] def balancedIndex (q : ℕ) (i : Fin q) (S : Set.powersetCard (Fin q) (q / 2)) :
    Bool := decide (i ∈ S.val)

/-- A table of the required weight exists at every alphabet size. -/
theorem balancedIndex_nonempty (q : ℕ) : Nonempty (Set.powersetCard (Fin q) (q / 2)) :=
  ⟨Set.powersetCard.ofFinEmb _ _ (Fin.castLEEmb (Nat.div_le_self q 2))⟩

variable {q : ℕ} {m : ℝ}

private theorem balancedIndex_sum (heven : Even q) (S : Set.powersetCard (Fin q) (q / 2)) :
    ∑ i, sign (balancedIndex q i S) = 0 := by
  have h (i : Fin q) :
      sign (balancedIndex q i S) = 2 * (if i ∈ S.val then 1 else 0) - 1 := by
    by_cases hi : i ∈ S.val <;> norm_num [balancedIndex, sign, hi]
  have hf : univ.filter (· ∈ S.val) = S.val := by ext; simp
  simp only [h, sum_sub_distrib, ← mul_sum, sum_boole, hf, sum_const, nsmul_eq_mul, mul_one,
    card_univ, Fintype.card_fin, Set.powersetCard.card_eq, sub_eq_zero]
  exact_mod_cast Nat.two_mul_div_two_of_even heven

private theorem balancedIndex_row (heven : Even q) (i : Fin q) :
    (𝔼 S, sign (balancedIndex q i S)) = 0 := by
  have h : q / 2 + q / 2 = Fintype.card (Fin q) := by
    rw [Fintype.card_fin, ← two_mul, Nat.two_mul_div_two_of_even heven]
  have he : (𝔼 S, sign (balancedIndex q i S)) = 𝔼 S, -sign (balancedIndex q i S) := by
    refine Fintype.expect_equiv (Set.powersetCard.compl h) _ _ fun S => ?_
    by_cases hi : i ∈ S.val <;> simp [balancedIndex, sign, hi]
  rw [expect_neg_distrib] at he
  linarith

private theorem balancedIndex_pair (heven : Even q) (i j : Fin q) :
    ((q : ℝ) - 1) * (𝔼 S, sign (balancedIndex q j S) * sign (balancedIndex q i S)) =
      (if i = j then (q : ℝ) else 0) - 1 := by
  have := balancedIndex_nonempty q
  let r (k : Fin q) := 𝔼 S, sign (balancedIndex q k S) * sign (balancedIndex q i S)
  have hii : r i = 1 := by
    have hs (e : Bool) : sign e * sign e = 1 := by cases e <;> norm_num [sign]
    simp only [r, hs, Fintype.expect_const]
  change ((q : ℝ) - 1) * r j = _
  by_cases hij : i = j
  · subst j
    simp [hii]
  have hk (k : Fin q) (hne : k ≠ i) : r k = r j := by
    let π := Equiv.swap k j
    let e : Equiv.Perm (Set.powersetCard (Fin q) (q / 2)) :=
      π.finsetCongr.subtypeEquiv fun S => by
        simp only [Set.powersetCard.mem_iff, Equiv.finsetCongr_apply, card_map]
    refine Fintype.expect_equiv e _ _ fun S => ?_
    have he : (e S).val = S.val.map π.toEmbedding := rfl
    simp only [balancedIndex, he, mem_map_equiv, π, Equiv.symm_swap, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hne.symm hij]
  have hz : ∑ k, r k = 0 := by
    simp only [r, ← expect_sum_comm, ← sum_mul, balancedIndex_sum heven, zero_mul,
      Fintype.expect_const]
  have hsum : ∑ k, (r k - r j) = r i - r j :=
    Fintype.sum_eq_single i fun k hne => sub_eq_zero.mpr (hk k hne)
  rw [sum_sub_distrib, hz, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hii] at hsum
  rw [ite_eq_right hij]
  linarith

private theorem balancedIndex_double (heven : Even q) (p : Fin q → ℝ) (i : Fin q) :
    ((q : ℝ) - 1) * bias (flip (balancedIndex q)) (bias (balancedIndex q) p) i =
      p i - 𝔼 j, p j := by
  have : Nonempty (Fin q) := ⟨i⟩
  simp only [bias, flip, expect_mul]
  rw [expect_comm, mul_expect]
  calc
    _ = 𝔼 j, ((if i = j then (q : ℝ) else 0) * p j - p j) := by
      refine expect_congr rfl fun j _ => ?_
      simp only [mul_assoc, ← mul_expect]
      rw [mul_left_comm, balancedIndex_pair heven]
      ring
    _ = _ := by
      rw [expect_sub_distrib]
      congr 1
      simpa only [Fintype.card_fin] using expect_boole_mul p i

private theorem balancedIndex_left (heven : Even q) (hm : 0 < m)
    (hsize : m ^ 4 ≤ (q : ℝ) - 1) (p : Fin q → ℝ) :
    (𝔼 S, bias (balancedIndex q) p S ^ 2) ≤ (𝔼 i, p i ^ 2) / m ^ 4 := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_right hsize
    (expect_nonneg fun _ _ => sq_nonneg _)) ?_
  simp only [sq]
  rw [bias_swap, mul_expect]
  calc
    _ = 𝔼 i, (p i * p i - p i * (𝔼 j, p j)) := by
      refine expect_congr rfl fun i _ => ?_
      rw [mul_left_comm, balancedIndex_double heven, mul_sub]
    _ ≤ _ := by
      rw [expect_sub_distrib, ← expect_mul]
      exact sub_le_self _ (mul_self_nonneg _)

/-- The two orientations of balanced index obey the same squared-norm bound.
For example, `q = 10002` addresses suffice for `m = 10`. -/
theorem mixing_balancedIndex (heven : Even q) (hm : 0 < m)
    (hsize : m ^ 4 ≤ (q : ℝ) - 1) : Mixing (balancedIndex q) m := by
  refine ⟨balancedIndex_row heven, fun S => ?_, balancedIndex_left heven hm hsize, fun w => ?_⟩
  · rw [Fintype.expect_eq_sum_div_card, balancedIndex_sum heven, zero_div]
  · let p := bias (flip (balancedIndex q)) w
    have h := (expect_mul_sq_le_sq_mul_sq univ w (bias (balancedIndex q) p)).trans
      (mul_le_mul_of_nonneg_left (balancedIndex_left heven hm hsize p)
        (expect_nonneg fun _ _ => sq_nonneg _))
    rw [bias_swap] at h
    change (𝔼 i, p i * p i) ^ 2 ≤ _ at h
    rw [show (𝔼 i, p i * p i) = 𝔼 i, p i ^ 2 from by simp only [sq]] at h
    change (𝔼 i, p i ^ 2) ≤ _
    rcases (expect_nonneg (s := univ) (f := fun i => p i ^ 2) fun i _ => sq_nonneg _).eq_or_lt
        with hzero | hpos
    · rw [← hzero]
      exact div_nonneg (expect_nonneg fun _ _ => sq_nonneg _) (by positivity)
    · apply (mul_le_mul_iff_left₀ hpos).mp
      rw [sq] at h
      exact h.trans_eq (by ring)

private example : Mixing (balancedIndex 10002) 10 :=
  mixing_balancedIndex (by norm_num [Nat.even_iff]) (by norm_num) (by norm_num)

end Cslib.Communication.Conical
