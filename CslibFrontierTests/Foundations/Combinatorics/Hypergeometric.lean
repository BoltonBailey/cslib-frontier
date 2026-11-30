/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.BinomialTail
import CslibFrontier.Foundations.Combinatorics.Hypergeometric
import CslibFrontier.Foundations.Combinatorics.Hypergeometric.Chernoff
import CslibFrontier.Foundations.Combinatorics.Hypergeometric.Hoeffding
import CslibFrontier.Foundations.Combinatorics.Hypergeometric.LowerTail
import CslibFrontier.Foundations.Data.Nat.Choose
import Mathlib.Tactic.NormNum

/-!
# Ordinary-import tests for hypergeometric exponential concentration bounds

Exercises the public theorems in `Choose`, `BinomialTail`, `Hypergeometric`, `Hoeffding`,
`Chernoff`, and `LowerTail` on concrete non-vacuous instances and boundary cases (`r = 0`,
`p ≤ t`, `δ = 0`, `t = 0`, `K = 0`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Combinatorics.Hypergeometric

open Cslib Cslib.Hypergeometric Finset

-- `Nat.choose_div_choose_le_pow`: concrete interior instance (`2/4`, `j = 2`) and `j = 0` boundary.
example :
    ((2 : ℕ).choose 2 : ℝ) / ((4 : ℕ).choose 2 : ℝ) ≤ ((2 : ℝ) / 4) ^ 2 ∧
    ((2 : ℕ).choose 0 : ℝ) / ((4 : ℕ).choose 0 : ℝ) ≤ ((2 : ℝ) / 4) ^ 0 :=
  ⟨Nat.choose_div_choose_le_pow (by decide) (by decide) 2 (by decide),
   Nat.choose_div_choose_le_pow (by decide) (by decide) 0 (by decide)⟩

-- `Cslib.one_sub_add_mul_exp_le`: positive, negative, and zero `s`.
example :
    1 - (1 / 4 : ℝ) + (1 / 4) * Real.exp 2 ≤ Real.exp ((1 / 4) * 2 + 2 ^ 2 / 8) ∧
    1 - (1 / 4 : ℝ) + (1 / 4) * Real.exp (-2) ≤ Real.exp ((1 / 4) * (-2) + (-2) ^ 2 / 8) ∧
    1 - (1 / 4 : ℝ) + (1 / 4) * Real.exp 0 ≤ Real.exp ((1 / 4) * 0 + 0 ^ 2 / 8) :=
  ⟨one_sub_add_mul_exp_le (by norm_num) (by norm_num) 2,
   one_sub_add_mul_exp_le (by norm_num) (by norm_num) (-2),
   one_sub_add_mul_exp_le (by norm_num) (by norm_num) 0⟩

-- `Cslib.sum_choose_card_inter_powersetCard`: concrete `r = 2` and boundary `r = 0`.
example :
    ∑ J ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
      (#(({0, 1, 2} : Finset (Fin 4)) ∩ J)).choose 2 = 3 ∧
    ∑ J ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
      (#(({0, 1, 2} : Finset (Fin 4)) ∩ J)).choose 0 = 6 := by
  have h2 := sum_choose_card_inter_powersetCard (s := (Finset.univ : Finset (Fin 4)))
    (U := ({0, 1, 2} : Finset (Fin 4))) (ℓ := 2) (r := 2) (subset_univ _) (by decide)
  have h0 := sum_choose_card_inter_powersetCard (s := (Finset.univ : Finset (Fin 4)))
    (U := ({0, 1, 2} : Finset (Fin 4))) (ℓ := 2) (r := 0) (subset_univ _) (by decide)
  exact ⟨h2.trans (by decide), h0.trans (by decide)⟩

-- `hypergeometric_mgf_le_binomial` and `hypergeometric_mgf_le_binomial_sample`:
-- positive `t = 1`, tight `t = 0`, and `K = 0` boundary.
example :
    let A : Finset (Fin 4) := {0, 1}
    ∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, Real.exp (1 * ((A ∩ S).card : ℝ)) ≤
      (((Finset.univ : Finset (Fin 4)).powersetCard 2).card : ℝ) *
        (1 - ((2 : ℕ) : ℝ) / (Fintype.card (Fin 4) : ℝ) +
          (((2 : ℕ) : ℝ) / (Fintype.card (Fin 4) : ℝ)) * Real.exp 1) ^ A.card ∧
    ∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, Real.exp (0 * ((A ∩ S).card : ℝ)) ≤
      (((Finset.univ : Finset (Fin 4)).powersetCard 2).card : ℝ) *
        (1 - (A.card : ℝ) / (Fintype.card (Fin 4) : ℝ) +
          ((A.card : ℝ) / (Fintype.card (Fin 4) : ℝ)) * Real.exp 0) ^ 2 ∧
    ∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 0, Real.exp (1 * ((A ∩ S).card : ℝ)) ≤
      (((Finset.univ : Finset (Fin 4)).powersetCard 0).card : ℝ) *
        (1 - ((0 : ℕ) : ℝ) / (Fintype.card (Fin 4) : ℝ) +
          (((0 : ℕ) : ℝ) / (Fintype.card (Fin 4) : ℝ)) * Real.exp 1) ^ A.card := by
  intro A
  have h4 : 0 < Fintype.card (Fin 4) := by rw [Fintype.card_fin]; omega
  have h24 : 2 ≤ Fintype.card (Fin 4) := by rw [Fintype.card_fin]; omega
  exact ⟨hypergeometric_mgf_le_binomial (K := 2) (t := 1) h24 h4 A (by norm_num),
    hypergeometric_mgf_le_binomial_sample (K := 2) (t := 0) h24 h4 A (by norm_num),
    hypergeometric_mgf_le_binomial (K := 0) (t := 1) (Nat.zero_le _) h4 A (by norm_num)⟩

-- `hypergeometric_sum_exp_le` and `without_replacement_chernoff`:
-- interior `δ = 1`, `t = 1` and boundary `δ = 0`, `t = 0`.
example :
    let S : Finset (Fin 4) := {0, 1}
    ∑ T ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, Real.exp (1 * ((S ∩ T).card : ℝ)) ≤
      ((Fintype.card (Fin 4)).choose 2 : ℝ) *
        Real.exp ((((2 : ℕ) : ℝ) / Fintype.card (Fin 4) * S.card) * (Real.exp 1 - 1)) ∧
    ∑ T ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2, Real.exp (0 * ((S ∩ T).card : ℝ)) ≤
      ((Fintype.card (Fin 4)).choose 2 : ℝ) *
        Real.exp ((((2 : ℕ) : ℝ) / Fintype.card (Fin 4) * S.card) * (Real.exp 0 - 1)) ∧
    ((((Finset.univ : Finset (Fin 4)).powersetCard 2).filter fun T =>
        (1 + (1 : ℝ)) * ((((2 : ℕ) : ℝ) / Fintype.card (Fin 4)) * S.card) ≤
          ((S ∩ T).card : ℝ)).card : ℝ) ≤
      ((Fintype.card (Fin 4)).choose 2 : ℝ) *
        Real.exp (-((1 : ℝ) ^ 2 * ((((2 : ℕ) : ℝ) / Fintype.card (Fin 4)) * S.card) / (2 + 1))) ∧
    ((((Finset.univ : Finset (Fin 4)).powersetCard 2).filter fun T =>
        (1 + (0 : ℝ)) * ((((2 : ℕ) : ℝ) / Fintype.card (Fin 4)) * S.card) ≤
          ((S ∩ T).card : ℝ)).card : ℝ) ≤
      ((Fintype.card (Fin 4)).choose 2 : ℝ) *
        Real.exp (-((0 : ℝ) ^ 2 * ((((2 : ℕ) : ℝ) / Fintype.card (Fin 4)) * S.card) /
          (2 + 0))) := by
  intro S
  have h4 : 0 < Fintype.card (Fin 4) := by rw [Fintype.card_fin]; omega
  have h24 : 2 ≤ Fintype.card (Fin 4) := by rw [Fintype.card_fin]; omega
  exact ⟨hypergeometric_sum_exp_le (ℓ := 2) (t := 1) S h24 h4 (by norm_num),
    hypergeometric_sum_exp_le (ℓ := 2) (t := 0) S h24 h4 (by norm_num),
    without_replacement_chernoff (ℓ := 2) (δ := 1) S h4 h24 (by norm_num),
    without_replacement_chernoff (ℓ := 2) (δ := 0) S h4 h24 (by norm_num)⟩

-- `hypergeometric_upper_tail_le`: interior `η = 1 / 2` and boundary `η = 0`, `K = 0`.
example :
    let A : Finset (Fin 4) := {0, 1}
    ((((Finset.univ : Finset (Fin 4)).powersetCard 2).filter fun S =>
        (((2 : ℕ) : ℝ) / (Fintype.card (Fin 4) : ℝ) + 1 / 2) * (A.card : ℝ) ≤
          ((A ∩ S).card : ℝ)).card : ℝ) ≤
      (((Finset.univ : Finset (Fin 4)).powersetCard 2).card : ℝ) *
        Real.exp (-2 * (1 / 2 : ℝ) ^ 2 * (A.card : ℝ)) ∧
    ((((Finset.univ : Finset (Fin 4)).powersetCard 2).filter fun S =>
        (((2 : ℕ) : ℝ) / (Fintype.card (Fin 4) : ℝ) + 0) * (A.card : ℝ) ≤
          ((A ∩ S).card : ℝ)).card : ℝ) ≤
      (((Finset.univ : Finset (Fin 4)).powersetCard 2).card : ℝ) *
        Real.exp (-2 * (0 : ℝ) ^ 2 * (A.card : ℝ)) ∧
    ((((Finset.univ : Finset (Fin 4)).powersetCard 0).filter fun S =>
        (((0 : ℕ) : ℝ) / (Fintype.card (Fin 4) : ℝ) + 1 / 2) * (A.card : ℝ) ≤
          ((A ∩ S).card : ℝ)).card : ℝ) ≤
      (((Finset.univ : Finset (Fin 4)).powersetCard 0).card : ℝ) *
        Real.exp (-2 * (1 / 2 : ℝ) ^ 2 * (A.card : ℝ)) := by
  intro A
  have h4 : 0 < Fintype.card (Fin 4) := by rw [Fintype.card_fin]; omega
  have h24 : 2 ≤ Fintype.card (Fin 4) := by rw [Fintype.card_fin]; omega
  exact ⟨hypergeometric_upper_tail_le (K := 2) (η := 1 / 2) h24 h4 A (by norm_num),
    hypergeometric_upper_tail_le (K := 2) (η := 0) h24 h4 A (by norm_num),
    hypergeometric_upper_tail_le (K := 0) (η := 1 / 2) (Nat.zero_le _) h4 A (by norm_num)⟩

-- `hypergeometric_lower_tail_lt`: non-empty strict tail (`r = 2`, `p = 1 / 2`, `t = 1 / 4`,
-- witnessed by `{2, 3}` meeting `{0, 1}` in `0 < 1 / 2` elements) plus `r = 0` and `p ≤ t` edges.
example :
    let A : Finset (Fin 4) := {0, 1}
    ({2, 3} : Finset (Fin 4)) ∈
      ((Finset.powersetCard 2 (Finset.univ : Finset (Fin 4))).filter fun S₁ =>
        ((S₁ ∩ A).card : ℝ) < (1 / 2 - 1 / 4) * ((2 : ℕ) : ℝ)) ∧
    (((Finset.powersetCard 2 (Finset.univ : Finset (Fin 4))).filter fun S₁ =>
        ((S₁ ∩ A).card : ℝ) < (1 / 2 - 1 / 4) * ((2 : ℕ) : ℝ)).card : ℝ) /
        ((Fintype.card (Fin 4)).choose 2 : ℝ) <
      Real.exp (-2 * (1 / 4 : ℝ) ^ 2 * ((2 : ℕ) : ℝ)) ∧
    (((Finset.powersetCard 0 (Finset.univ : Finset (Fin 4))).filter fun S₁ =>
        ((S₁ ∩ A).card : ℝ) < (1 / 2 - 1 / 4) * ((0 : ℕ) : ℝ)).card : ℝ) /
        ((Fintype.card (Fin 4)).choose 0 : ℝ) <
      Real.exp (-2 * (1 / 4 : ℝ) ^ 2 * ((0 : ℕ) : ℝ)) ∧
    (((Finset.powersetCard 2 (Finset.univ : Finset (Fin 4))).filter fun S₁ =>
        ((S₁ ∩ A).card : ℝ) < (1 / 4 - 1 / 2) * ((2 : ℕ) : ℝ)).card : ℝ) /
        ((Fintype.card (Fin 4)).choose 2 : ℝ) <
      Real.exp (-2 * (1 / 2 : ℝ) ^ 2 * ((2 : ℕ) : ℝ)) := by
  intro A
  have h4 : 0 < Fintype.card (Fin 4) := by rw [Fintype.card_fin]; omega
  have h24 : 2 ≤ Fintype.card (Fin 4) := by rw [Fintype.card_fin]; omega
  have hcard : A.card = 2 := Finset.card_pair (by decide)
  have hA_half : (1 / 2 : ℝ) * (Fintype.card (Fin 4) : ℝ) ≤ (A.card : ℝ) := by
    rw [hcard, Fintype.card_fin]; norm_num
  have hA_quarter : (1 / 4 : ℝ) * (Fintype.card (Fin 4) : ℝ) ≤ (A.card : ℝ) := by
    rw [hcard, Fintype.card_fin]; norm_num
  have hmem : ({2, 3} : Finset (Fin 4)) ∈
      ((Finset.powersetCard 2 (Finset.univ : Finset (Fin 4))).filter fun S₁ =>
        ((S₁ ∩ A).card : ℝ) < (1 / 2 - 1 / 4) * ((2 : ℕ) : ℝ)) := by
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, Finset.card_pair (by decide)⟩, ?_⟩
    have hinter : (({2, 3} : Finset (Fin 4)) ∩ A).card = 0 := by decide
    rw [hinter]; norm_num
  exact ⟨hmem,
    hypergeometric_lower_tail_lt (p := 1 / 2) (t := 1 / 4) (r := 2) A h4 h24
      (by norm_num) (by norm_num) (by norm_num) hA_half,
    hypergeometric_lower_tail_lt (p := 1 / 2) (t := 1 / 4) (r := 0) A h4 (Nat.zero_le _)
      (by norm_num) (by norm_num) (by norm_num) hA_half,
    hypergeometric_lower_tail_lt (p := 1 / 4) (t := 1 / 2) (r := 2) A h4 h24
      (by norm_num) (by norm_num) (by norm_num) hA_quarter⟩

end CslibFrontierTests.Foundations.Combinatorics.Hypergeometric
