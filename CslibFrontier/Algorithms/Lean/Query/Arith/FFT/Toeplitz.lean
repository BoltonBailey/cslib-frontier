/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Algorithms.Lean.Query.Arith.Defs
public import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Complex
public import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Cost
public import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Defs
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Toeplitz
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Log

import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Correctness
import CslibFrontier.Algorithms.Lean.Query.Arith.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# FFT-Based Toeplitz Matrix-Vector Multiplication in the Arithmetic Query Model

Reduces multiplication by an `n × n` complex Toeplitz matrix `T_{i,j} = τ(i - j)` to a single
cyclic convolution of length `N = 2 ^ (fftLog n + 1) ≤ 4 * n` executed via `Cslib.Query.fftMul`
in `Cslib.FreeM (ArithQuery ℂ)`.

Note on cost model: `countQueries_toeplitzMulVec_le` counts `ArithQuery ℂ` oracle operations only;
preprocessing and bit costs are outside that count.

## Main definitions

* `Cslib.Query.fftLog`: FFT exponent `Nat.log 2 (max 1 n) + 1` with `2 * n ≤ 2^(k+1) ≤ 4 * n`.
* `Cslib.Query.padToeplitz`: wrap-around Toeplitz kernel padding.
* `Cslib.Query.toeplitzMulVec`: `FreeM (ArithQuery ℂ)` Toeplitz matrix-vector product.

## Main results

* `Cslib.Query.eval_toeplitzMulVec`: exactness of `toeplitzMulVec` under `ArithQuery.honest`.
* `Cslib.Query.eval_toeplitzMulVec_eq_mulVec`: exactness stated in terms of
  `Cslib.Matrix.toeplitz` and `Matrix.mulVec`.
* `Cslib.Query.countQueries_toeplitzMulVec_le`: query complexity bound
  `≤ 28 * n * (Nat.log 2 n + 2)` for every `n ≥ 1`.
-/

public section

namespace Cslib.Query

open Cslib Cslib.FreeM

/-- FFT exponent `k = Nat.log 2 (max 1 n) + 1`, giving transform length `N = 2 ^ (k + 1)`
satisfying `2 * n ≤ N ≤ 4 * n` for every `n ≥ 1`. -/
def fftLog (n : ℕ) : ℕ :=
  Nat.log 2 (max 1 n) + 1

theorem two_mul_le_two_pow_fftLog (n : ℕ) : 2 * n ≤ 2 ^ (fftLog n + 1) := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hpos : 0 < max 1 n := by omega
    have hlt : max 1 n < 2 ^ (Nat.log 2 (max 1 n) + 1) :=
      Nat.lt_pow_succ_log_self one_lt_two (max 1 n)
    have h1 : 2 ^ (fftLog n + 1) = 2 * 2 ^ (Nat.log 2 (max 1 n) + 1) := by
      rw [fftLog, pow_succ']
    omega

theorem two_pow_fftLog_le_four_mul {n : ℕ} (hn : 1 ≤ n) :
    2 ^ (fftLog n + 1) ≤ 4 * n := by
  have hmax : max 1 n = n := max_eq_right hn
  have hle : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h1 : 2 ^ (fftLog n + 1) = 4 * 2 ^ Nat.log 2 n := by
    rw [fftLog, hmax, pow_succ, pow_succ]; ring
  omega

/-- Wrap-around Toeplitz kernel padding: places `τ(r)` at `0 ≤ r < n` and `τ(r - N)` at
`N - n < r < N`, where `N = 2 ^ (fftLog n + 1)`. -/
def padToeplitz (n : ℕ) (τ : ℤ → ℂ) : Fin (2 ^ (fftLog n + 1)) → ℂ :=
  fun r =>
    if (r : ℕ) < n then τ (r : ℤ)
    else if 2 ^ (fftLog n + 1) - n < (r : ℕ) then τ ((r : ℤ) - (2 ^ (fftLog n + 1) : ℤ))
    else 0

/-- **FFT-based Toeplitz matrix-vector product** `toeplitzMulVec n τ v` in `FreeM (ArithQuery ℂ)`:
evaluates `i ↦ ∑ j : Fin n, τ(i - j) * v j` in `O(n log n)` arithmetic queries. -/
noncomputable def toeplitzMulVec (n : ℕ) (τ : ℤ → ℂ) (v : Fin n → ℂ) :
    FreeM (ArithQuery ℂ) (Fin n → ℂ) := do
  let c ← fftMul (fftLog n) (complexRootPowTwo (fftLog n))
    (((2 ^ (fftLog n + 1) : ℕ) : ℂ)⁻¹)
    (zeroPad (2 ^ (fftLog n + 1)) v) (padToeplitz n τ)
  return fun i => c ⟨i.val, lt_of_lt_of_le i.isLt (by have := two_mul_le_two_pow_fftLog n; omega)⟩

/-- **Exact correctness of `toeplitzMulVec`**: under the honest arithmetic oracle,
`toeplitzMulVec n τ v` computes `∑ j, τ(i - j) * v j` exactly. -/
theorem eval_toeplitzMulVec (n : ℕ) (τ : ℤ → ℂ) (v : Fin n → ℂ) :
    (toeplitzMulVec n τ v).eval ArithQuery.honest =
      fun i : Fin n => ∑ j : Fin n, τ ((i : ℤ) - (j : ℤ)) * v j := by
  have hN : 2 * n ≤ 2 ^ (fftLog n + 1) := two_mul_le_two_pow_fftLog n
  have hnInv : (((2 ^ (fftLog n + 1) : ℕ) : ℂ)⁻¹) * (2 : ℂ) ^ (fftLog n + 1) = 1 := by
    have hne : (2 : ℂ) ^ (fftLog n + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    rw [Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel₀ hne]
  simp only [toeplitzMulVec, FreeM.eval_bind, FreeM.eval_pure]
  rw [eval_fftMul (complexRootPowTwo_pow_eq_neg_one (fftLog n)) hnInv]
  funext i
  simp only [Cslib.cyclicConv]
  set N := 2 ^ (fftLog n + 1)
  have hsplit : (∑ r : Fin N, zeroPad N v r * padToeplitz n τ (⟨i.val, by omega⟩ - r)) =
      ∑ j : Fin n, v j * padToeplitz n τ (⟨i.val, by omega⟩ - ⟨j.val, by omega⟩) := by
    have hfilt : (∑ r : Fin N, zeroPad N v r * padToeplitz n τ (⟨i.val, by omega⟩ - r)) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin N => (r : ℕ) < n),
          zeroPad N v r * padToeplitz n τ (⟨i.val, by omega⟩ - r) :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr => by
        have hnr : ¬((r : ℕ) < n) := fun h => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [zeroPad, hnr]).symm
    rw [hfilt]
    refine Finset.sum_bij (fun r hr => ⟨r.val, (Finset.mem_filter.mp hr).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun r₁ _ r₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
      (fun r hr => by simp [zeroPad, (Finset.mem_filter.mp hr).2])
  rw [hsplit]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  congr 1
  simp only [padToeplitz]
  have hsub_val : ((⟨i.val, by omega⟩ - ⟨j.val, by omega⟩ : Fin N) : ℕ) =
      if j.val ≤ i.val then i.val - j.val else N + i.val - j.val := by
    simp only [Fin.val_sub]
    split_ifs with hji
    · have heq : N - j.val + i.val = N + (i.val - j.val) := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  rw [hsub_val]
  have hN_eq : 2 ^ (fftLog n + 1) = N := rfl
  simp only [hN_eq]
  have hi : i.val < n := i.isLt
  have hj : j.val < n := j.isLt
  by_cases hji : j.val ≤ i.val
  · simp only [hji, ↓reduceIte, show i.val - j.val < n by omega]
    congr 1; omega
  · simp only [hji, ↓reduceIte, show ¬(N + i.val - j.val < n) by omega,
      show N - n < N + i.val - j.val by omega]
    congr 1
    have hZ : (2 : ℤ) ^ (fftLog n + 1) = (N : ℤ) := by push_cast [N]; rfl
    rw [hZ]
    omega

/-- **Exact correctness in terms of `Matrix.toeplitz` and `Matrix.mulVec`**:
the signed kernel `τ(i - j)` corresponds to the diagonal vector
`k ↦ τ(k - (n - 1))` on `Fin (n + n - 1)`. -/
theorem eval_toeplitzMulVec_eq_mulVec (n : ℕ) (τ : ℤ → ℂ) (v : Fin n → ℂ) :
    (toeplitzMulVec n τ v).eval ArithQuery.honest =
      Matrix.mulVec (Matrix.toeplitz (m := n) (n := n)
        (fun k : Fin (n + n - 1) => τ ((k : ℤ) - ((n - 1 : ℕ) : ℤ)))) v := by
  rw [eval_toeplitzMulVec]
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.toeplitz_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  have hi : i.val < n := i.isLt
  have hj : j.val < n := j.isLt
  omega

/-- **Query complexity of `toeplitzMulVec`**: at most `28 * n * (Nat.log 2 n + 2)` `ArithQuery ℂ`
operations for every `n ≥ 1`. -/
theorem countQueries_toeplitzMulVec_le {n : ℕ} (hn : 1 ≤ n)
    (oracle : {ι : Type} → ArithQuery ℂ ι → ι) (τ : ℤ → ℂ) (v : Fin n → ℂ) :
    (toeplitzMulVec n τ v).countQueries oracle ≤ 28 * n * (Nat.log 2 n + 2) := by
  rw [ArithQuery.countQueries_eq_cost_weight_one]
  simp only [toeplitzMulVec, FreeM.cost_bind, FreeM.cost_pure, add_zero,
    ← ArithQuery.countQueries_eq_cost_weight_one]
  exact countQueries_fftMul_le_of_le_four_mul oracle hn (two_pow_fftLog_le_four_mul hn) _ _ _ _

end Cslib.Query
