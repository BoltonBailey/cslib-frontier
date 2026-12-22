/-
Copyright (c) 2026 Aviv Bar Natan and Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, finite tensor rank and its asymptotic growth)

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Degeneration
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Rank
public import Mathlib.Analysis.Subadditive
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Power
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Specialization

/-!
# Asymptotic rank of a tensor

The asymptotic rank is the limit of the roots of the ranks of tensor powers (building on the
zero-`Real` tensor rank `Cslib.Tensor.rank` from `Foundations.LinearAlgebra.Tensor.Rank`). The limit
exists by submultiplicativity, including for a zero tensor and over a commutative semiring.

Asymptotic rank is at most rank, monotone under restriction, multiplicative on tensor powers and
does not increase under a change of coefficients. Over an infinite field it is also monotone under
degeneration: if `S` is a degeneration of `T`, then `tpow k S` is a degeneration of `tpow k T`,
which is a restriction of the unit tensor of a minimal decomposition, so `tpow k S` is a
degeneration of that unit tensor, and Bini's conversion
`Cslib.Tensor.IsDegen.exists_rank_tpow` ([Bini][Bini1980]) bounds the ranks of the powers of
`tpow k S` by `rank (tpow k T)` up to a factor polynomial in the exponent, which taking roots
removes.

## Main definitions

* `Cslib.Tensor.asymptoticRank`: the limit of `rank (tpow m T) ^ (1 / m)`.

## Main results

* `Cslib.Tensor.tendsto_rank_tpow`: the roots of the ranks of tensor powers converge.
* `Cslib.Tensor.asymptoticRank_nonneg`, `Cslib.Tensor.asymptoticRank_le_rank`,
  `Cslib.Tensor.asymptoticRank_eq_zero_or_one_le`: elementary bounds.
* `Cslib.Tensor.asymptoticRank_le_of_isRestriction`: monotonicity under restriction.
* `Cslib.Tensor.asymptoticRank_tpow`: `asymptoticRank (tpow n T) = asymptoticRank T ^ n`.
* `Cslib.Tensor.asymptoticRank_map_le`: a change of coefficients does not increase it.
* `Cslib.Tensor.asymptoticRank_le_of_isDegen`: monotonicity under degeneration over an infinite
  field.

## References

* [D. Bini, *Relations between exact and approximate bilinear algorithms*][Bini1980]
-/

public section

namespace Cslib.Tensor

open Filter Topology

variable {R X Y Z : Type*} [CommSemiring R] [Finite X] [Finite Y]

private theorem submultiplicative_rank_tpow (T : Tensor R X Y Z) :
    Submultiplicative (fun m : ℕ => (rank (tpow m T) : ℝ)) := by
  intro m n
  dsimp only
  rw [tpow_add, rank_reindex]
  exact_mod_cast rank_le_iff.mpr ((rank_spec (tpow m T)).tprod (rank_spec (tpow n T)))

/-- The infimum of the roots of the ranks of the positive tensor powers. -/
noncomputable def asymptoticRank (T : Tensor R X Y Z) : ℝ := (submultiplicative_rank_tpow T).lim

/-- The roots of the ranks of tensor powers converge to the asymptotic rank. -/
theorem tendsto_rank_tpow (T : Tensor R X Y Z) :
    Tendsto (fun m : ℕ => (rank (tpow m T) : ℝ) ^ (m : ℝ)⁻¹) atTop (𝓝 (asymptoticRank T)) :=
  (submultiplicative_rank_tpow T).tendsto_lim fun _ => Nat.cast_nonneg _

theorem asymptoticRank_nonneg (T : Tensor R X Y Z) : 0 ≤ asymptoticRank T :=
  ge_of_tendsto' (tendsto_rank_tpow T) fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- The asymptotic rank is at most the rank. -/
theorem asymptoticRank_le_rank (T : Tensor R X Y Z) : asymptoticRank T ≤ rank T := by
  refine le_of_tendsto (tendsto_rank_tpow T) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have h : (rank (tpow m T) : ℝ) ≤ (rank T : ℝ) ^ m := by
    exact_mod_cast rank_le_iff.mpr ((rank_spec T).tpow m)
  calc (rank (tpow m T) : ℝ) ^ (m : ℝ)⁻¹ ≤ ((rank T : ℝ) ^ m) ^ (m : ℝ)⁻¹ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) h (by positivity)
    _ = rank T := Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by omega)

/-- The asymptotic rank is `0` or at least `1`: every root of a natural number is `0` or at
least `1`. -/
theorem asymptoticRank_eq_zero_or_one_le (T : Tensor R X Y Z) :
    asymptoticRank T = 0 ∨ 1 ≤ asymptoticRank T := by
  have hev : ∀ᶠ m : ℕ in atTop,
      (rank (tpow m T) : ℝ) ^ (m : ℝ)⁻¹ ∈ ({0} ∪ Set.Ici 1 : Set ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Ici]
    rcases Nat.eq_zero_or_pos (rank (tpow m T)) with h | h
    · left
      rw [h, Nat.cast_zero, Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.2 (by omega)))]
    · exact Or.inr (Real.one_le_rpow (by exact_mod_cast h) (by positivity))
  simpa only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Ici] using
    (isClosed_singleton.union isClosed_Ici).mem_of_tendsto (tendsto_rank_tpow T) hev

/-- Asymptotic rank is monotone under restriction. -/
theorem asymptoticRank_le_of_isRestriction {X' Y' Z' : Type*} [Fintype X'] [Fintype Y']
    [Fintype Z'] {T : Tensor R X Y Z} {S : Tensor R X' Y' Z'} (h : IsRestriction T S) :
    asymptoticRank T ≤ asymptoticRank S :=
  le_of_tendsto_of_tendsto' (tendsto_rank_tpow T) (tendsto_rank_tpow S) fun m =>
    Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast rank_le_of_isRestriction (h.tpow m)) (by positivity)

/-- The asymptotic rank of a tensor power is the power of the asymptotic rank. -/
theorem asymptoticRank_tpow (T : Tensor R X Y Z) {n : ℕ} (hn : n ≠ 0) :
    asymptoticRank (tpow n T) = asymptoticRank T ^ n := by
  have hrank (m : ℕ) : rank (tpow m (tpow n T)) = rank (tpow (m * n) T) := by
    obtain ⟨e₁, e₂, e₃, h⟩ := exists_reindex_tpow_mul m n T
    rw [h, rank_reindex]
  have hmul : Tendsto (fun m : ℕ => m * n) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun m hm => hm.trans (Nat.le_mul_of_pos_right m
      (Nat.pos_of_ne_zero hn))⟩
  refine tendsto_nhds_unique (tendsto_rank_tpow (tpow n T)) ?_
  refine (((tendsto_rank_tpow T).comp hmul).pow n).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [Function.comp_apply, hrank, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  congr 1
  push_cast
  field_simp

/-- Mapping the entries along a ring homomorphism does not increase the asymptotic rank. -/
theorem asymptoticRank_map_le {R' : Type*} [CommSemiring R'] (f : R →+* R')
    (T : Tensor R X Y Z) : asymptoticRank (T.map f) ≤ asymptoticRank T := by
  refine le_of_tendsto_of_tendsto' (tendsto_rank_tpow (T.map f)) (tendsto_rank_tpow T) fun m => ?_
  have h : (tpow m T).map f = tpow m (T.map f) :=
    funext fun _ => funext fun _ => funext fun _ => by
      simp only [Tensor.map_apply, tpow_apply, map_prod]
  refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by positivity)
  exact_mod_cast rank_le_iff.mpr (h ▸ (rank_spec (tpow m T)).map f)

/-- The roots `(D m + 1) ^ (1 / m)` of a linear function of `m` converge to `1`. -/
private theorem tendsto_mul_add_one_rpow_inv (D : ℕ) :
    Tendsto (fun m : ℕ => ((D * m + 1 : ℕ) : ℝ) ^ (m : ℝ)⁻¹) atTop (𝓝 1) := by
  have hinv : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun m : ℕ => ((D + 1 : ℕ) : ℝ) ^ (m : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow (by positivity : ((D + 1 : ℕ) : ℝ) ≠ 0)).tendsto.comp hinv
  have hm : Tendsto (fun m : ℕ => (m : ℝ) ^ (m : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa only [Function.comp_def, one_div] using tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_one] using hc.mul hm) ?_ ?_
  · filter_upwards with m
    exact Real.one_le_rpow (by exact_mod_cast Nat.le_add_left 1 _) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with m hm
    rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by positivity)
    have h : D * m + 1 ≤ (D + 1) * m := by
      rw [add_mul, one_mul]
      exact Nat.add_le_add_left hm _
    exact_mod_cast h

/-- **Asymptotic rank is monotone under degeneration** over an infinite field: for every `k`,
Bini's conversion ([Bini][Bini1980]) applied to `tpow k S` as a degeneration of the unit tensor
`unit (rank (tpow k T))` gives `asymptoticRank S ^ k ≤ rank (tpow k T)`. -/
theorem asymptoticRank_le_of_isDegen {K X' Y' Z' : Type*} [Field K] [Infinite K] [Finite Z]
    [Fintype X'] [Fintype Y'] [Fintype Z'] {h : ℕ} {S : Tensor K X Y Z} {T : Tensor K X' Y' Z'}
    (hST : IsDegen h S T) : asymptoticRank S ≤ asymptoticRank T := by
  refine ge_of_tendsto (tendsto_rank_tpow T) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : k ≠ 0 := by omega
  obtain ⟨D, hD⟩ := ((hST.tpow k).trans_isRestriction (rank_spec (tpow k T))).exists_rank_tpow
  have hpow : asymptoticRank S ^ k ≤ rank (tpow k T) := by
    rw [← asymptoticRank_tpow S hk0]
    have hlim := (tendsto_mul_add_one_rpow_inv D).mul_const (rank (tpow k T) : ℝ)
    rw [one_mul] at hlim
    refine le_of_tendsto_of_tendsto (tendsto_rank_tpow (tpow k S)) hlim ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hle : (rank (tpow m (tpow k S)) : ℝ) ≤
        ((D * m + 1 : ℕ) : ℝ) * (rank (tpow k T) : ℝ) ^ m := by
      exact_mod_cast rank_le_iff.mpr (hD m)
    calc (rank (tpow m (tpow k S)) : ℝ) ^ (m : ℝ)⁻¹
        ≤ (((D * m + 1 : ℕ) : ℝ) * (rank (tpow k T) : ℝ) ^ m) ^ (m : ℝ)⁻¹ :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)
      _ = ((D * m + 1 : ℕ) : ℝ) ^ (m : ℝ)⁻¹ * (rank (tpow k T) : ℝ) := by
          rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
            Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by omega)]
  calc asymptoticRank S = (asymptoticRank S ^ k) ^ (k : ℝ)⁻¹ :=
        (Real.pow_rpow_inv_natCast (asymptoticRank_nonneg S) hk0).symm
    _ ≤ (rank (tpow k T) : ℝ) ^ (k : ℝ)⁻¹ :=
        Real.rpow_le_rpow (pow_nonneg (asymptoticRank_nonneg S) k) hpow (by positivity)

end Cslib.Tensor
