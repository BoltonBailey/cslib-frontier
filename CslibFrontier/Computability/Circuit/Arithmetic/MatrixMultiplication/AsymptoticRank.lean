/-
Copyright (c) 2026 Aviv Bar Natan and Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.StrassenRank
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.AsymptoticRank

/-!
# The asymptotic rank of a fixed square matrix product

At each fixed side `n ≥ 2`, the asymptotic rank of the matrix multiplication tensor is
`n ^ omega K`. The rank criterion bounds each root from below. On the other side, a uniform
rank bound at any larger exponent bounds the limit because taking roots removes its leading
constant. [OpenAI][OpenAI2026MatrixExponentNineFourths], Corollary 1.2 and §2.4, evaluates
this limit at `n ^ (9 / 4 : ℝ)` over every field. The identity here expresses it in terms
of the native division-free circuit exponent of any nontrivial commutative semiring.

## Main results

* `Cslib.Circuits.Arithmetic.MatrixMultiplication.rpow_omega_le_asymptoticRank_mm`: the lower
  bound `n ^ omega K ≤ asymptoticRank (mm n n n)` at every side.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.asymptoticRank_mm`: equality at every side
  `n ≥ 2`.
-/

public section

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication

open Cslib.Tensor Filter
open scoped Topology

private theorem root_rpow_side_pow (n j : ℕ) (hj : 0 < j) (s : ℝ) :
    (((n ^ j : ℕ) : ℝ) ^ s) ^ (j : ℝ)⁻¹ = (n : ℝ) ^ s := by
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg n),
    ← Real.rpow_mul (Nat.cast_nonneg n)]
  congr 1
  field_simp

/-- At every side `n`, including `0` and `1`, `n ^ omega K` is at most the asymptotic rank of
square matrix multiplication: every rank decomposition of a power `mm (n ^ j) (n ^ j) (n ^ j)` pays
the exponent. -/
theorem rpow_omega_le_asymptoticRank_mm (K : Type*) [CommSemiring K] [Nontrivial K] (n : ℕ) :
    (n : ℝ) ^ omega K ≤ asymptoticRank (mm n n n : Tensor K _ _ _) := by
  apply ge_of_tendsto (tendsto_rank_tpow _)
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hlow : ((n ^ j : ℕ) : ℝ) ^ omega K ≤ (rank (tpow j (mm n n n : Tensor K _ _ _)) : ℝ) := by
    obtain ⟨e, h⟩ := exists_reindex_mm_pow (R := K) n j
    have hr := rank_reindex e e e (tpow j (mm n n n : Tensor K _ _ _))
    rw [← h] at hr
    exact hr ▸ rpow_omega_le_of_rank_mm (rank_spec _)
  simpa only [root_rpow_side_pow n j hj] using Real.rpow_le_rpow
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) hlow (by positivity : (0 : ℝ) ≤ (j : ℝ)⁻¹)

/-- At every side `n ≥ 2`, the asymptotic rank of square matrix multiplication equals
`n ^ omega K` over any nontrivial commutative semiring. -/
theorem asymptoticRank_mm (K : Type*) [CommSemiring K] [Nontrivial K] (n : ℕ) (hn : 2 ≤ n) :
    asymptoticRank (mm n n n : Tensor K _ _ _) = (n : ℝ) ^ omega K := by
  let T := (mm n n n : Tensor K _ _ _)
  have hside (j : ℕ) :
      rank (tpow j T) = rank (mm (n ^ j) (n ^ j) (n ^ j) : Tensor K _ _ _) := by
    obtain ⟨e, h⟩ := exists_reindex_mm_pow (R := K) n j
    rw [h, rank_reindex]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by lia)
  apply le_antisymm
  · refine ge_of_tendsto ((Real.continuousAt_const_rpow hn0.ne').tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (omega K)))) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    obtain ⟨c, hc, hcost⟩ := exists_rank_mm_le_rpow K hs
    have hcroot : Tendsto (fun j : ℕ => c ^ (j : ℝ)⁻¹) atTop (𝓝 1) := by
      have hinv : Tendsto (fun j : ℕ => (j : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa only [Function.comp_def, Real.rpow_zero] using
        (Real.continuousAt_const_rpow hc.ne').tendsto.comp hinv
    apply le_of_tendsto_of_tendsto (tendsto_rank_tpow T)
      (by simpa using hcroot.mul_const ((n : ℝ) ^ s))
    filter_upwards [eventually_ge_atTop 1] with j hj
    obtain ⟨r, hbound, hr⟩ := hcost (n ^ j) (Nat.one_le_pow _ _ (by lia))
    have hle : (rank (tpow j T) : ℝ) ≤ r := by
      rw [hside]
      exact_mod_cast rank_le_iff.mpr hr
    have hh := Real.rpow_le_rpow (Nat.cast_nonneg _) (hle.trans hbound)
      (by positivity : (0 : ℝ) ≤ (j : ℝ)⁻¹)
    simpa only [Real.mul_rpow hc.le (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      root_rpow_side_pow n j hj] using hh
  · exact rpow_omega_le_asymptoticRank_mm K n

end Cslib.Circuits.Arithmetic.MatrixMultiplication
