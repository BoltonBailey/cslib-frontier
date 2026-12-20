/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Probability.PMF
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Scaling identity for zero-padded uniform averages

When a uniform average over `Fin N` (`0 < N`) is embedded into a larger uniform domain `Fin M`
(`N ≤ M`, such as `M = dyadicSize N`) by returning `0` on padding indices `i ≥ N`, rescaling each
average by its domain size gives the same total sum. Kept in this leaf module (following
`CslibFrontier.Probability.Uniform.Translate`) because `CslibFrontier.Probability.UniformNat` has
over 500 transitive importers.

## Main results

* `Cslib.Probability.mul_uniform_eq_padded_ite`: `N` times the average of `f` on `Fin N` equals
  `M` times the average of `fun i => if i < N then f i else 0` on `Fin M` whenever `0 < N ≤ M`.
* `Cslib.Probability.sum_fin_dyadic_split`: splitting an `ENNReal` sum over `Fin M` at `m ≤ M`
  into the active prefix `Fin m` plus the `(M - m)` constant tail.
* `Cslib.Probability.uniformOfFintype_bind_dite_eq_bind_uniform`: replacing a slot-dependent branch
  under `PMF.uniformOfFintype (Fin M)` (`m ≤ M`) by its uniform average over `Fin m` preserves the
  exact `PMF` law.
-/

public section

namespace Cslib.Probability

open scoped BigOperators

/-- Embedding a uniform real average over `Fin N` (`0 < N`) into `Fin M` (`N ≤ M`) with zero
padding on indices `i ≥ N` preserves the size-scaled average. -/
theorem mul_uniform_eq_padded_ite (N M : ℕ) (hN : 0 < N) (hNM : N ≤ M) (f : ℕ → ℝ) :
    (N : ℝ) * ((∑ i : Fin N, f i.val) / N) =
      (M : ℝ) * ((∑ i : Fin M, if i.val < N then f i.val else 0) / M) := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le hN hNM).ne'
  rw [mul_div_cancel₀ _ hNne, mul_div_cancel₀ _ hMne,
    Fin.sum_univ_eq_sum_range f N,
    Fin.sum_univ_eq_sum_range (fun i => if i < N then f i else 0) M,
    ← Finset.sum_range_add_sum_Ico _ hNM]
  have h1 : ∑ i ∈ Finset.range N, (if i < N then f i else 0) = ∑ i ∈ Finset.range N, f i :=
    Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.mp hi)
  have h2 : ∑ i ∈ Finset.Ico N M, (if i < N then f i else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hi).1)
  rw [h1, h2, add_zero]

/-- Splitting a finite `ENNReal` sum over `Fin M` at `m ≤ M` separates the active prefix `Fin m`
from the constant padding tail of length `M - m`. -/
theorem sum_fin_dyadic_split {m M : ℕ} (hle : m ≤ M) (f : Fin m → ENNReal) (c : ENNReal) :
    ∑ j : Fin M, (if h : j.val < m then f ⟨j.val, h⟩ else c) =
      (∑ i : Fin m, f i) + ((M - m : ℕ) : ENNReal) * c := by
  let g : ℕ → ENNReal := fun k => if h : k < m then f ⟨k, h⟩ else c
  calc
    ∑ j : Fin M, (if h : j.val < m then f ⟨j.val, h⟩ else c)
      = ∑ k ∈ Finset.range M, g k := Fin.sum_univ_eq_sum_range g M
    _ = (∑ k ∈ Finset.range m, g k) + ∑ k ∈ Finset.Ico m M, g k :=
        (Finset.sum_range_add_sum_Ico g hle).symm
    _ = (∑ i : Fin m, f i) + ((M - m : ℕ) : ENNReal) * c := by
        congr 1
        · rw [← Fin.sum_univ_eq_sum_range g m]
          exact Finset.sum_congr rfl fun i _ => by simp [g, i.isLt]
        · have hc : ∀ k ∈ Finset.Ico m M, g k = c := fun k hk => by
            simp [g, Nat.not_lt_of_ge (Finset.mem_Ico.mp hk).left]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

/-- Replacing a slot-dependent branch under `PMF.uniformOfFintype (Fin M)` (`m ≤ M`, `[NeZero m]`,
`[NeZero M]`) by its uniform average over `Fin m` preserves the exact `PMF` law on every active
index `j < m`. -/
theorem uniformOfFintype_bind_dite_eq_bind_uniform {α : Type*} {m M : ℕ}
    [NeZero m] [NeZero M] (hle : m ≤ M) (f : Fin m → PMF α) (fallback : PMF α) :
    (PMF.uniformOfFintype (Fin M)).bind
        (fun j => if h : j.val < m then f ⟨j.val, h⟩ else fallback) =
      (PMF.uniformOfFintype (Fin M)).bind
        (fun j => if j.val < m then (PMF.uniformOfFintype (Fin m)).bind f else fallback) := by
  ext x
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_fin, tsum_fintype,
    ← Finset.mul_sum, apply_dite (fun (μ : PMF α) => μ x), apply_ite (fun (μ : PMF α) => μ x)]
  congr 1
  have h1 := sum_fin_dyadic_split hle (fun i : Fin m => f i x) (fallback x)
  have h2 := sum_fin_dyadic_split hle
    (fun _ : Fin m => (m : ENNReal)⁻¹ * ∑ i : Fin m, f i x) (fallback x)
  rw [h1]
  refine Eq.trans ?_ (by simpa only [dite_eq_ite] using h2.symm)
  congr 1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (by exact_mod_cast NeZero.ne m) (ENNReal.natCast_ne_top m), one_mul]

end Cslib.Probability
