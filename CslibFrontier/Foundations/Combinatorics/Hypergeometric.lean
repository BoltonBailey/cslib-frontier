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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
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
  let P := (s.powersetCard ℓ ×ˢ U.powersetCard r).filter fun p => p.2 ⊆ p.1
  have h1 : P.card = ∑ J ∈ s.powersetCard ℓ, (#(U ∩ J)).choose r := by
    rw [card_filter, sum_product]
    refine sum_congr rfl fun J _ => ?_
    rw [← card_filter, ← card_powersetCard r (U ∩ J)]
    congr 1; ext T
    simp only [mem_filter, mem_powersetCard, subset_inter_iff]
    tauto
  have h2 : P.card = (#U).choose r * (#s - r).choose (ℓ - r) := by
    rw [card_filter, sum_product_right]
    have hcol : ∀ T ∈ U.powersetCard r,
        ∑ J ∈ s.powersetCard ℓ, (if T ⊆ J then 1 else 0) = (#s - r).choose (ℓ - r) := by
      intro T hT
      obtain ⟨hTU, hTr⟩ := mem_powersetCard.mp hT
      rw [← card_filter, card_filter_powersetCard_subset T s ℓ (hTU.trans hU) (by omega), hTr]
    rw [sum_congr rfl hcol, sum_const, card_powersetCard, smul_eq_mul]
  exact h1.symm.trans h2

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
    have hd := Nat.descFactorial_eq_factorial_mul_choose n 2
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.mul_one, Nat.sub_zero,
      Nat.factorial_two] at hd
    linarith
  have h := congrArg (2 * ·) (sum_choose_card_inter_powersetCard hU hℓ)
  rw [Finset.mul_sum] at h
  simpa only [h2, ← mul_assoc] using h

/-- The first moment, multiplied out: `n ∑_J #(U ∩ J) = #U ℓ C(n, ℓ)` with `n = #s`. -/
theorem card_mul_sum_card_inter_powersetCard (hU : U ⊆ s) :
    #s * ∑ J ∈ s.powersetCard ℓ, #(U ∩ J) = #U * ℓ * (#s).choose ℓ := by
  rcases ℓ with _ | ℓ
  · simp
  rw [sum_card_inter_powersetCard hU (by omega), Nat.add_sub_cancel]
  rcases hs : #s with _ | n
  · simp
  have h := Nat.add_one_mul_choose_eq n ℓ
  simp only [Nat.add_sub_cancel]
  calc (n + 1) * (#U * n.choose ℓ) = #U * ((n + 1) * n.choose ℓ) := by ring
    _ = #U * ((n + 1).choose (ℓ + 1) * (ℓ + 1)) := by rw [h]
    _ = _ := by ring

private theorem mul_sub_one_eq_zero_of_lt_two {n : ℕ} (h : n < 2) : n * (n - 1) = 0 := by
  rcases n with _ | _ | n <;> [rfl; rfl; omega]

/-- The second factorial moment, multiplied out:
`n (n - 1) ∑_J #(U ∩ J) (#(U ∩ J) - 1) = #U (#U - 1) ℓ (ℓ - 1) C(n, ℓ)` with `n = #s`. -/
theorem card_mul_sum_card_inter_mul_sub_one_powersetCard (hU : U ⊆ s) :
    #s * (#s - 1) * ∑ J ∈ s.powersetCard ℓ, #(U ∩ J) * (#(U ∩ J) - 1) =
      #U * (#U - 1) * (ℓ * (ℓ - 1)) * (#s).choose ℓ := by
  rcases Nat.lt_or_ge ℓ 2 with hℓ | hℓ
  · -- a set of at most one element meets `U` in at most one element
    rw [sum_eq_zero fun J hJ => mul_sub_one_eq_zero_of_lt_two
      ((card_le_card inter_subset_right).trans_lt ((mem_powersetCard.1 hJ).2.trans_lt hℓ)),
      mul_sub_one_eq_zero_of_lt_two hℓ]
    simp
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ', ℓ = ℓ' + 2 := ⟨ℓ - 2, by omega⟩
  rw [sum_card_inter_mul_sub_one_powersetCard hU hℓ, Nat.add_sub_cancel, Nat.succ_sub_one]
  rcases Nat.lt_or_ge #s 2 with hs | hs
  · simp [Nat.choose_eq_zero_of_lt (hs.trans_le (Nat.le_add_left 2 ℓ)),
      mul_sub_one_eq_zero_of_lt_two hs]
  obtain ⟨n, hn⟩ : ∃ n, #s = n + 2 := ⟨#s - 2, by omega⟩
  rw [hn, Nat.add_sub_cancel, Nat.succ_sub_one]
  have h₁ := Nat.add_one_mul_choose_eq n ℓ
  have h₂ := Nat.add_one_mul_choose_eq (n + 1) (ℓ + 1)
  calc (n + 2) * (n + 1) * (#U * (#U - 1) * n.choose ℓ)
      = #U * (#U - 1) * ((n + 2) * ((n + 1) * n.choose ℓ)) := by ring
    _ = #U * (#U - 1) * ((n + 2) * (n + 1).choose (ℓ + 1) * (ℓ + 1)) := by rw [h₁]; ring
    _ = #U * (#U - 1) * ((n + 2).choose (ℓ + 2) * (ℓ + 2) * (ℓ + 1)) := by rw [h₂]
    _ = _ := by ring

/-- `x (x - 1)` in `ℕ` casts to `x (x - 1)` in `ℝ`, since both vanish at `x = 0`. -/
private theorem natCast_mul_natCast_sub_one (x : ℕ) :
    (x : ℝ) * ((x - 1 : ℕ) : ℝ) = x * ((x : ℝ) - 1) := by
  rcases x with _ | x
  · simp
  · push_cast [Nat.add_sub_cancel]
    ring

/-- The second factorial moment of `#(U ∩ J)` is at most the square of the first moment:
`(#s)² ∑_J #(U ∩ J) (#(U ∩ J) - 1) ≤ (#U)² ℓ² C(#s, ℓ)`. -/
private theorem sq_card_mul_sum_card_inter_mul_sub_one_powersetCard_le (hU : U ⊆ s) :
    (#s : ℝ) ^ 2 * ∑ J ∈ s.powersetCard ℓ, (#(U ∩ J) : ℝ) * ((#(U ∩ J) : ℝ) - 1) ≤
      (#U : ℝ) ^ 2 * (ℓ : ℝ) ^ 2 * (#s).choose ℓ := by
  set P := s.powersetCard ℓ
  set X : Finset α → ℝ := fun J => (#(U ∩ J) : ℝ)
  set c : ℝ := (#s : ℝ)
  set a : ℝ := (#U : ℝ)
  set b : ℝ := (ℓ : ℝ)
  set M : ℝ := ((#s).choose ℓ : ℝ)
  have hM : 0 ≤ M := by positivity
  have hS₂ : c * (c - 1) * ∑ J ∈ P, X J * (X J - 1) = a * (a - 1) * (b * (b - 1)) * M := by
    simpa only [Nat.cast_mul, Nat.cast_sum, natCast_mul_natCast_sub_one] using
      congrArg (Nat.cast (R := ℝ)) (card_mul_sum_card_inter_mul_sub_one_powersetCard (ℓ := ℓ) hU)
  rcases Nat.lt_or_ge #s 2 with hs | hs
  · have hsum : ∑ J ∈ P, X J * (X J - 1) = 0 := sum_eq_zero fun J _ => by
      have h0 := mul_sub_one_eq_zero_of_lt_two
        (((card_le_card (inter_subset_left (s₂ := J))).trans (card_le_card hU)).trans_lt hs)
      simpa only [Nat.cast_mul, natCast_mul_natCast_sub_one, Nat.cast_zero] using
        congrArg (Nat.cast (R := ℝ)) h0
    rw [hsum, mul_zero]
    positivity
  have hc : (2 : ℝ) ≤ c := by simp only [c]; exact_mod_cast hs
  have hac : a ≤ c := by simp only [a, c]; exact_mod_cast card_le_card hU
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  -- `(c - 1) a² b² - c a (a - 1) b (b - 1) = a b ((c - a) (b - 1) + a (c - 1)) ≥ 0`
  have hfac : 0 ≤ a * b * ((c - a) * (b - 1) + a * (c - 1)) := by
    rcases Nat.eq_zero_or_pos ℓ with h | h
    · simp [b, h]
    have hb1 : (1 : ℝ) ≤ b := by simp only [b]; exact_mod_cast h
    exact mul_nonneg (mul_nonneg ha hb) (add_nonneg (mul_nonneg (sub_nonneg.2 hac)
      (sub_nonneg.2 hb1)) (mul_nonneg ha (by linarith)))
  refine le_of_mul_le_mul_left ?_ (show 0 < c - 1 by linarith)
  have hmul : (c - 1) * (c ^ 2 * ∑ J ∈ P, X J * (X J - 1)) =
      c * (a * (a - 1) * (b * (b - 1)) * M) := by rw [← hS₂]; ring
  have hring : (c - 1) * (a ^ 2 * b ^ 2 * M) - c * (a * (a - 1) * (b * (b - 1)) * M) =
      M * (a * b * ((c - a) * (b - 1) + a * (c - 1))) := by ring
  linarith [mul_nonneg hM hfac]

/-- **The variance of `#(U ∩ J)` is at most its mean**: over the `ℓ`-subsets `J` of `s`, with
`n = #s`, `∑_J (n #(U ∩ J) - #U ℓ)² ≤ n #U ℓ C(n, ℓ)`. -/
theorem sum_card_inter_sub_sq_le (hU : U ⊆ s) :
    ∑ J ∈ s.powersetCard ℓ, ((#s : ℝ) * #(U ∩ J) - #U * ℓ) ^ 2 ≤
      #s * #U * ℓ * (#s).choose ℓ := by
  set P := s.powersetCard ℓ
  set X : Finset α → ℝ := fun J => (#(U ∩ J) : ℝ)
  set c : ℝ := (#s : ℝ)
  set a : ℝ := (#U : ℝ)
  set b : ℝ := (ℓ : ℝ)
  set M : ℝ := ((#s).choose ℓ : ℝ)
  have hP : (#P : ℝ) = M := by simp [P, M]
  have hS₁ : c * ∑ J ∈ P, X J = a * b * M := by
    simpa only [Nat.cast_mul, Nat.cast_sum] using
      congrArg (Nat.cast (R := ℝ)) (card_mul_sum_card_inter_powersetCard (ℓ := ℓ) hU)
  have hexp : ∑ J ∈ P, (c * X J - a * b) ^ 2 = c ^ 2 * ∑ J ∈ P, X J * (X J - 1) +
      (c - 2 * a * b) * (c * ∑ J ∈ P, X J) + #P * (a ^ 2 * b ^ 2) := by
    have hsq (J : Finset α) : (c * X J - a * b) ^ 2 =
        c ^ 2 * (X J * (X J - 1)) + (c - 2 * a * b) * (c * X J) + a ^ 2 * b ^ 2 := by ring
    simp only [hsq, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]; ring
  change ∑ J ∈ P, (c * X J - a * b) ^ 2 ≤ c * a * b * M
  have hring : (c - 2 * a * b) * (a * b * M) + M * (a ^ 2 * b ^ 2) =
      c * a * b * M - a ^ 2 * b ^ 2 * M := by ring
  rw [hexp, hS₁, hP]
  linarith [sq_card_mul_sum_card_inter_mul_sub_one_powersetCard_le (ℓ := ℓ) hU]

/-- **Chebyshev's inequality for `#(U ∩ J)`**: with `n = #s` and `n m ≤ #U ℓ` (so `m` is at most
the mean), the `ℓ`-subsets `J` of `s` meeting `U` in fewer than `m` elements number at most
`n #U ℓ C(n, ℓ) / (#U ℓ - n m)²`. -/
theorem card_filter_card_inter_lt_mul_sq_le (hU : U ⊆ s) {m : ℕ} (hm : #s * m ≤ #U * ℓ) :
    (#{J ∈ s.powersetCard ℓ | #(U ∩ J) < m} : ℝ) * ((#U : ℝ) * ℓ - #s * m) ^ 2 ≤
      #s * #U * ℓ * (#s).choose ℓ := by
  refine (card_filter_mul_le_sum _ _ _ (fun _ _ => sq_nonneg _) fun J _ hJ => ?_).trans
    (sum_card_inter_sub_sq_le hU)
  have hX : (#(U ∩ J) : ℝ) ≤ m := by exact_mod_cast hJ.le
  have hcX : (#s : ℝ) * #(U ∩ J) ≤ #s * m := mul_le_mul_of_nonneg_left hX (by positivity)
  calc ((#U : ℝ) * ℓ - #s * m) ^ 2 ≤ (#U * ℓ - #s * #(U ∩ J)) ^ 2 :=
        pow_le_pow_left₀ (by cast_linarith [hm]) (by cast_linarith) 2
    _ = (#s * #(U ∩ J) - #U * ℓ) ^ 2 := by ring

/-- **Most `ℓ`-subsets meet `U` in at least half the expected number of elements**: if the
expected size `μ = #U ℓ / #s` of `U ∩ J` is at least `8`, at most half of the `ℓ`-subsets `J` of
`s` meet `U` in fewer than `m ≤ μ / 2` elements. -/
theorem two_mul_card_filter_card_inter_lt_le (hU : U ⊆ s) (hs : 0 < #s)
    (hμ : 8 * #s ≤ #U * ℓ) {m : ℕ} (hm : 2 * m * #s ≤ #U * ℓ) :
    2 * #{J ∈ s.powersetCard ℓ | #(U ∩ J) < m} ≤ (#s).choose ℓ := by
  have hm' : #s * m ≤ #U * ℓ := by nlinarith
  have h := card_filter_card_inter_lt_mul_sq_le (ℓ := ℓ) hU hm'
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_ofNat]
  have hc : (0 : ℝ) < #s := by exact_mod_cast hs
  have hμR : 8 * (#s : ℝ) ≤ #U * ℓ := by exact_mod_cast hμ
  have hmR : 2 * (m : ℝ) * #s ≤ #U * ℓ := by exact_mod_cast hm
  have hK : (0 : ℝ) ≤ #{J ∈ s.powersetCard ℓ | #(U ∩ J) < m} := by positivity
  rw [mul_assoc (#s : ℝ)] at h
  generalize (#{J ∈ s.powersetCard ℓ | #(U ∩ J) < m} : ℝ) = K at h hK ⊢
  generalize ((#U : ℝ) * ℓ) = μ at h hμR hmR
  generalize (((#s).choose ℓ : ℕ) : ℝ) = M at h ⊢
  generalize (#s : ℝ) = c at h hc hμR hmR
  -- `K (μ / 2)² ≤ K (μ - c m)² ≤ c μ M`, and `μ ≥ 8 c`
  have h₁ : K * (μ / 2) ^ 2 ≤ c * μ * M :=
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith) (show μ / 2 ≤ μ - c * m by linarith) 2) hK).trans
      (by linarith)
  have h₂ : K * μ ≤ 4 * c * M := by
    refine le_of_mul_le_mul_right ?_ (show 0 < μ by linarith)
    calc K * μ * μ = 4 * (K * (μ / 2) ^ 2) := by ring
      _ ≤ 4 * (c * μ * M) := by linarith
      _ = 4 * c * M * μ := by ring
  refine le_of_mul_le_mul_left ?_ (show 0 < 4 * c by linarith)
  calc 4 * c * (2 * K) = K * (8 * c) := by ring
    _ ≤ K * μ := mul_le_mul_of_nonneg_left hμR hK
    _ ≤ 4 * c * M := h₂

end Cslib
