/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.Data.Finset.Markov
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random subsets meet a fixed set in about its expected size

For a set `U` of `u` elements of an `n`-element set `s` and a uniformly random `ℓ`-subset `J` of
`s`, the size `X = #(U ∩ J)` has a hypergeometric distribution. Double counting gives its factorial
moments: `n 𝔼[X] = u ℓ` (`card_mul_sum_card_inter_powersetCard`) and
`n (n - 1) 𝔼[X (X - 1)] = u (u - 1) ℓ (ℓ - 1)` (`card_mul_sum_card_inter_mul_sub_one_powersetCard`),
so the variance of `X` is at most its mean `μ = u ℓ / n` (`sum_card_inter_sub_sq_le`). By
Chebyshev's inequality `X < m ≤ μ` with probability at most `μ / (μ - m)²`
(`card_filter_card_inter_lt_mul_sq_le`), so at most half of the `ℓ`-subsets meet `U` in fewer than
`μ / 2` elements once `μ ≥ 8` (`two_mul_card_filter_card_inter_lt_le`).

## Main results

* `Cslib.sum_choose_card_inter_powersetCard`: the `r`-th binomial moment of `#(U ∩ J)` over the
  `ℓ`-subsets `J`.
* `Cslib.sum_card_inter_powersetCard`, `Cslib.sum_card_inter_mul_sub_one_powersetCard`: the
  first two factorial moments of `#(U ∩ J)` over the `ℓ`-subsets `J`.
* `Cslib.sum_card_inter_sub_sq_le`: the variance is at most the mean.
* `Cslib.card_filter_card_inter_lt_mul_sq_le`: Chebyshev's inequality.
* `Cslib.two_mul_card_filter_card_inter_lt_le`: most `ℓ`-subsets meet `U` in at least half the
  expected number of elements.
-/

public section

namespace Cslib

open Finset

variable {α : Type*} [DecidableEq α] {s U : Finset α} {ℓ : ℕ}

/-- **Binomial moments of `#(U ∩ J)`**: summed over the `ℓ`-subsets `J` of `s`,
`C(#(U ∩ J), r)` counts every `r`-subset of `U` once for each `ℓ`-subset of `s` containing it. -/
theorem sum_choose_card_inter_powersetCard (hU : U ⊆ s) {r : ℕ} (hr : r ≤ ℓ) :
    ∑ J ∈ s.powersetCard ℓ, (#(U ∩ J)).choose r =
      (#U).choose r * (#s - r).choose (ℓ - r) := by
  calc ∑ J ∈ s.powersetCard ℓ, (#(U ∩ J)).choose r
      = ∑ J ∈ s.powersetCard ℓ, ∑ T ∈ U.powersetCard r, if T ⊆ J then 1 else 0 := by
        refine sum_congr rfl fun J _ => ?_
        rw [← card_powersetCard, ← card_filter]
        refine congrArg card (Finset.ext fun T => ?_)
        rw [mem_powersetCard, subset_inter_iff, mem_filter, mem_powersetCard, and_right_comm]
    _ = ∑ T ∈ U.powersetCard r, ∑ J ∈ s.powersetCard ℓ, if T ⊆ J then 1 else 0 := sum_comm
    _ = ∑ T ∈ U.powersetCard r, (#s - r).choose (ℓ - r) := sum_congr rfl fun T hT => by
        obtain ⟨hTU, hTr⟩ := mem_powersetCard.mp hT
        rw [← card_filter, card_filter_powersetCard_subset T s ℓ (hTU.trans hU) (hTr ▸ hr), hTr]
    _ = (#U).choose r * (#s - r).choose (ℓ - r) := by
        rw [sum_const, card_powersetCard, smul_eq_mul]

/-- **The first moment**: summed over the `ℓ`-subsets `J`, `#(U ∩ J)` counts every element of `U`
once for each `ℓ`-subset containing it. -/
theorem sum_card_inter_powersetCard (hU : U ⊆ s) (hℓ : 1 ≤ ℓ) :
    ∑ J ∈ s.powersetCard ℓ, #(U ∩ J) = #U * (#s - 1).choose (ℓ - 1) := by
  simpa only [Nat.choose_one_right] using sum_choose_card_inter_powersetCard hU hℓ

/-- **The second factorial moment**: summed over the `ℓ`-subsets `J`, `#(U ∩ J) (#(U ∩ J) - 1)`
counts every ordered pair of distinct elements of `U` once for each `ℓ`-subset containing both. -/
theorem sum_card_inter_mul_sub_one_powersetCard (hU : U ⊆ s) (hℓ : 2 ≤ ℓ) :
    ∑ J ∈ s.powersetCard ℓ, #(U ∩ J) * (#(U ∩ J) - 1) =
      #U * (#U - 1) * (#s - 2).choose (ℓ - 2) := by
  have h2 (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
    simpa [Nat.descFactorial_succ, mul_comm] using
      (Nat.descFactorial_eq_factorial_mul_choose n 2).symm
  have h := congrArg (2 * ·) (sum_choose_card_inter_powersetCard hU hℓ)
  rw [Finset.mul_sum] at h
  simpa only [h2, ← mul_assoc] using h

/-- The first moment, multiplied out: `n ∑_J #(U ∩ J) = #U ℓ C(n, ℓ)` with `n = #s`. -/
theorem card_mul_sum_card_inter_powersetCard (hU : U ⊆ s) :
    #s * ∑ J ∈ s.powersetCard ℓ, #(U ∩ J) = #U * ℓ * (#s).choose ℓ := by
  rcases ℓ with _ | ℓ
  · simp
  rcases hs : #s with _ | n
  · simp
  rw [sum_card_inter_powersetCard hU (Nat.succ_pos _), hs]
  simp only [Nat.succ_sub_one]
  rw [mul_left_comm, Nat.add_one_mul_choose_eq]
  ring

/-- The second factorial moment, multiplied out:
`n (n - 1) ∑_J #(U ∩ J) (#(U ∩ J) - 1) = #U (#U - 1) ℓ (ℓ - 1) C(n, ℓ)` with `n = #s`. -/
theorem card_mul_sum_card_inter_mul_sub_one_powersetCard (hU : U ⊆ s) :
    #s * (#s - 1) * ∑ J ∈ s.powersetCard ℓ, #(U ∩ J) * (#(U ∩ J) - 1) =
      #U * (#U - 1) * (ℓ * (ℓ - 1)) * (#s).choose ℓ := by
  rcases ℓ with _ | _ | ℓ
  · simp
  · rw [sum_eq_zero fun J hJ => Nat.mul_eq_zero.mpr (by
      have : #(U ∩ J) ≤ 1 := (card_le_card inter_subset_right).trans_eq (mem_powersetCard.1 hJ).2
      omega)]
    simp
  rcases hs : #s with _ | _ | n
  · simp
  · simp [Nat.choose_eq_zero_of_lt]
  rw [sum_card_inter_mul_sub_one_powersetCard hU (by omega), hs]
  simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_sub_cancel, Nat.succ_sub_one]
  rw [show (n + 2) * (n + 1) * (#U * (#U - 1) * n.choose ℓ) =
      #U * (#U - 1) * ((n + 2) * ((n + 1) * n.choose ℓ)) by ring,
    Nat.add_one_mul_choose_eq, ← mul_assoc (n + 2), Nat.add_one_mul_choose_eq]
  ring

/-- **The variance of `#(U ∩ J)` is at most its mean**: over the `ℓ`-subsets `J` of `s`, with
`n = #s`, `∑_J (n #(U ∩ J) - #U ℓ)² ≤ n #U ℓ C(n, ℓ)`. -/
theorem sum_card_inter_sub_sq_le (hU : U ⊆ s) :
    ∑ J ∈ s.powersetCard ℓ, ((#s : ℝ) * #(U ∩ J) - #U * ℓ) ^ 2 ≤
      #s * #U * ℓ * (#s).choose ℓ := by
  have hS₁ : (#s : ℝ) * ∑ J ∈ s.powersetCard ℓ, (#(U ∩ J) : ℝ) = #U * ℓ * (#s).choose ℓ := by
    exact_mod_cast card_mul_sum_card_inter_powersetCard (ℓ := ℓ) hU
  have hS₂ : (#s : ℝ) ^ 2 * ∑ J ∈ s.powersetCard ℓ, ((#(U ∩ J) * (#(U ∩ J) - 1) : ℕ) : ℝ) ≤
      (#U : ℝ) ^ 2 * ℓ ^ 2 * (#s).choose ℓ := by
    norm_cast
    rcases hs : #s with _ | _ | n
    · simp
    · rw [sum_eq_zero fun J _ => Nat.mul_eq_zero.mpr (by
        have : #(U ∩ J) ≤ 1 :=
          ((card_le_card inter_subset_left).trans (card_le_card hU)).trans_eq hs
        omega)]
      simp
    have h2 := card_mul_sum_card_inter_mul_sub_one_powersetCard (ℓ := ℓ) hU
    rw [hs, Nat.add_sub_cancel] at h2
    have hUs : #U ≤ n + 1 + 1 := hs ▸ card_le_card hU
    have hfac : (n + 1 + 1) * (#U - 1) ≤ (n + 1) * #U := by
      rcases hu : #U with _ | u
      · simp
      · simp only [Nat.add_sub_cancel]
        nlinarith
    have hprod := Nat.mul_le_mul_right (#U * ℓ * (n + 1 + 1).choose ℓ)
      (Nat.mul_le_mul hfac (Nat.sub_le ℓ 1))
    exact Nat.le_of_mul_le_mul_left
      (by linarith [congrArg ((n + 1 + 1) * ·) h2, hprod]) (Nat.succ_pos n)
  have hsq (J : Finset α) : ((#s : ℝ) * #(U ∩ J) - #U * ℓ) ^ 2 =
      (#s : ℝ) ^ 2 * ((#(U ∩ J) * (#(U ∩ J) - 1) : ℕ) : ℝ) +
        ((#s : ℝ) - 2 * #U * ℓ) * ((#s : ℝ) * #(U ∩ J)) + (#U : ℝ) ^ 2 * ℓ ^ 2 := by
    have hx : ((#(U ∩ J) : ℝ)) ^ 2 = ((#(U ∩ J) * (#(U ∩ J) - 1) : ℕ) : ℝ) + #(U ∩ J) := by
      exact_mod_cast (show #(U ∩ J) ^ 2 = #(U ∩ J) * (#(U ∩ J) - 1) + #(U ∩ J) by
        cases #(U ∩ J) <;> simp [sq, mul_add])
    rw [sub_sq, mul_pow, hx]
    ring
  simp only [hsq, sum_add_distrib, ← mul_sum, sum_const, card_powersetCard, nsmul_eq_mul, hS₁]
  linarith

/-- **Chebyshev's inequality for `#(U ∩ J)`**: with `n = #s` and `n m ≤ #U ℓ` (so `m` is at most
the mean), the `ℓ`-subsets `J` of `s` meeting `U` in fewer than `m` elements number at most
`n #U ℓ C(n, ℓ) / (#U ℓ - n m)²`. -/
theorem card_filter_card_inter_lt_mul_sq_le (hU : U ⊆ s) {m : ℕ} (hm : #s * m ≤ #U * ℓ) :
    (#{J ∈ s.powersetCard ℓ | #(U ∩ J) < m} : ℝ) * ((#U : ℝ) * ℓ - #s * m) ^ 2 ≤
      #s * #U * ℓ * (#s).choose ℓ := by
  refine (card_filter_mul_le_sum _ _ _ (fun _ _ => sq_nonneg _) fun J _ hJ => ?_).trans
    (sum_card_inter_sub_sq_le hU)
  have hcX : (#s : ℝ) * #(U ∩ J) ≤ #s * m := by cast_nlinarith
  cast_nlinarith

/-- **Most `ℓ`-subsets meet `U` in at least half the expected number of elements**: if the
expected size `μ = #U ℓ / #s` of `U ∩ J` is at least `8`, at most half of the `ℓ`-subsets `J` of
`s` meet `U` in fewer than `m ≤ μ / 2` elements. -/
theorem two_mul_card_filter_card_inter_lt_le (hU : U ⊆ s) (hs : 0 < #s)
    (hμ : 8 * #s ≤ #U * ℓ) {m : ℕ} (hm : 2 * m * #s ≤ #U * ℓ) :
    2 * #{J ∈ s.powersetCard ℓ | #(U ∩ J) < m} ≤ (#s).choose ℓ := by
  have h := card_filter_card_inter_lt_mul_sq_le (ℓ := ℓ) (m := m) hU (by nlinarith)
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_ofNat]
  have hμR : 8 * (#s : ℝ) ≤ #U * ℓ := by exact_mod_cast hμ
  set K : ℝ := (#{J ∈ s.powersetCard ℓ | #(U ∩ J) < m} : ℝ)
  set μ : ℝ := (#U : ℝ) * ℓ
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have h1 : μ ^ 2 ≤ 4 * (μ - #s * m) ^ 2 := by cast_nlinarith
  have h2 : K * μ ^ 2 ≤ 4 * (#s * μ * (#s).choose ℓ) := by nlinarith
  have h3 : 8 * (#s : ℝ) * (K * μ) ≤ μ * (K * μ) := mul_le_mul_of_nonneg_right hμR (by positivity)
  have hpos : (0 : ℝ) < 4 * (#s : ℝ) * μ := by cast_nlinarith
  nlinarith

end Cslib
