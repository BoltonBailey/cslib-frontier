/-
Copyright (c) 2026 Daniel M. Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daniel M. Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Lindsey
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Field

/-!
# Expected number of zero-sum subsets of independent random vectors over `𝔽₂`

Let `s_k`, for `k` in a finite index set `κ`, be independent random vectors in `𝔽₂ⁿ` with laws
`ν_k`. The subsets `a ⊆ κ` with `∑_{k ∈ a} s_k = 0` are the words of the binary code with
parity-check columns `s_k`, so their number is `2 ^ (|κ| - rank)`. Its expectation has an exact
Fourier formula:
`𝔼 #{a | ∑_{k ∈ a} s_k = 0} = 2 ^ (-n) ∑_φ ∏_k (1 + ν̂_k(φ))`, where
`ν̂_k(φ) = ∑_v ν_k(v) (-1) ^ (φ ⬝ᵥ v)` is the Fourier transform (bias) of `ν_k` at `φ`
(`Cslib.Code.sum_prod_mul_card_filter_sum_eq_zero`). For identically distributed vectors with
law `μ`, take `ν_k = μ` for every `k`; the product is then `(1 + μ̂(φ)) ^ |κ|`.

The proof writes the indicator of `∑_{k ∈ a} s_k = 0` with character orthogonality
(`Matrix.sum_neg_one_pow_val_dotProduct`), factors each character over the independent vectors,
and sums over `a` with `∏_k (1 + x_k) = ∑_a ∏_{k ∈ a} x_k`. The laws are arbitrary real weights
whose total is one; they are probability laws when nonnegative.

The deterministic analogue for tuples drawn from one fixed set is
`Cslib.Code.card_filter_sum_eq_zero_mul_two_pow`; for the uniform square matrix over a finite
field the expected kernel size is `Cslib.Probability.expect_card_ker_mulVecLin`.

## Main results

* `Cslib.Code.sum_prod_mul_card_filter_sum_eq_zero`: the Fourier formula for independent vectors.
-/

public section

namespace Cslib.Code

open Finset Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] in
/-- The character of a subset sum factors over the members of the subset. -/
private theorem neg_one_pow_val_dotProduct_sum (φ : ι → ZMod 2) (s : κ → ι → ZMod 2)
    (a : Finset κ) :
    (-1 : ℝ) ^ (φ ⬝ᵥ ∑ k ∈ a, s k).val =
      ∏ k, if k ∈ a then (-1 : ℝ) ^ (φ ⬝ᵥ s k).val else 1 := by
  rw [dotProduct_sum, ZMod.neg_one_pow_val_sum, Finset.prod_ite_mem, Finset.univ_inter]

/-- Averaging the factored character of `a` over independent vectors gives the product of the
Fourier coefficients of the laws in `a`. -/
private theorem sum_prod_mul_prod_ite (ν : κ → (ι → ZMod 2) → ℝ) (hν : ∀ k, ∑ v, ν k v = 1)
    (φ : ι → ZMod 2) (a : Finset κ) :
    ∑ s : κ → ι → ZMod 2, (∏ k, ν k (s k)) *
        ∏ k, (if k ∈ a then (-1 : ℝ) ^ (φ ⬝ᵥ s k).val else 1) =
      ∏ k ∈ a, ∑ v, ν k v * (-1 : ℝ) ^ (φ ⬝ᵥ v).val := by
  have e2 (k : κ) : (∑ v, ν k v * (if k ∈ a then (-1 : ℝ) ^ (φ ⬝ᵥ v).val else 1)) =
      if k ∈ a then ∑ v, ν k v * (-1 : ℝ) ^ (φ ⬝ᵥ v).val else 1 := by
    by_cases hk : k ∈ a
    · simp only [hk, ↓reduceIte]
    · simp only [hk, ↓reduceIte, mul_one]
      exact hν k
  rw [Finset.sum_congr rfl (fun s _ => (Finset.prod_mul_distrib).symm),
    ← Fintype.prod_sum (fun k v => ν k v * (if k ∈ a then (-1 : ℝ) ^ (φ ⬝ᵥ v).val else 1)),
    Finset.prod_congr rfl (fun k _ => e2 k), Finset.prod_ite_mem, Finset.univ_inter]

/-- **Expected number of zero-sum subsets.** For independent random vectors `s_k ∈ 𝔽₂ⁿ` with laws
`ν_k` (real weights of total one), the expected number of subsets `a` with `∑_{k ∈ a} s_k = 0` is
`2 ^ (-n) ∑_φ ∏_k (1 + ν̂_k(φ))`, where `ν̂_k(φ) = ∑_v ν_k(v) (-1) ^ (φ ⬝ᵥ v)`. -/
theorem sum_prod_mul_card_filter_sum_eq_zero (ν : κ → (ι → ZMod 2) → ℝ)
    (hν : ∀ k, ∑ v, ν k v = 1) :
    ∑ s : κ → ι → ZMod 2, (∏ k, ν k (s k)) *
        ((univ.filter fun a : Finset κ => ∑ k ∈ a, s k = 0).card : ℝ) =
      (∑ φ : ι → ZMod 2, ∏ k, (1 + ∑ v, ν k v * (-1 : ℝ) ^ (φ ⬝ᵥ v).val)) /
        2 ^ Fintype.card ι := by
  have hind (v : ι → ZMod 2) : (if v = 0 then (1 : ℝ) else 0) =
      (∑ φ : ι → ZMod 2, (-1 : ℝ) ^ (φ ⬝ᵥ v).val) / 2 ^ Fintype.card ι := by
    rw [sum_neg_one_pow_val_dotProduct]
    split_ifs
    · rw [div_self (by positivity)]
    · rw [zero_div]
  have hstep : ∑ s : κ → ι → ZMod 2, (∏ k, ν k (s k)) *
      ((univ.filter fun a : Finset κ => ∑ k ∈ a, s k = 0).card : ℝ) =
      (∑ φ : ι → ZMod 2, ∑ a : Finset κ, ∑ s : κ → ι → ZMod 2,
        (∏ k, ν k (s k)) * (∏ k, if k ∈ a then (-1 : ℝ) ^ (φ ⬝ᵥ s k).val else 1)) /
        2 ^ Fintype.card ι := by
    sum_ring [Finset.natCast_card_filter, hind, neg_one_pow_val_dotProduct_sum]
  rw [hstep]
  congr 1
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Finset.prod_one_add, Finset.powerset_univ]
  exact Finset.sum_congr rfl fun a _ => sum_prod_mul_prod_ite ν hν φ a

end Cslib.Code
