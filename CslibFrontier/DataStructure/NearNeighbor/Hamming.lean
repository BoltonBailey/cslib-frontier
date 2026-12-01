/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.NearNeighbor.LSH
public import CslibFrontier.Probability.LocalitySensitiveHash.BitSampling
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Probabilistic LSH query-failure step in Hamming space

This module formalizes the LSH exponent bound `ρ ≤ 1 / c` and probabilistic candidate-collision /
query-failure step on unbucketed point-set filtering for bit sampling in Hamming space (after
[IndykMotwani1998] and [HarPeledIndykMotwani2012], Section 3.2.1; not a bucketed sublinear
approximate near-neighbour data structure, tracked in #3361).

Bit sampling is `(r, c r, 1 - r / d, 1 - c r / d)`-sensitive for Hamming distance on words of
length `d` (`Cslib.Probability.isLocalitySensitive_bitSampling`). Concavity of `t ↦ log (1 - t)` at
`0` gives `ρ ≤ 1 / c` (`Cslib.DataStructure.NearNeighbor.rho_one_sub_le`), table count
`L < n ^ (1 / c) / p₁ + 1` (`numTables_bitSampling_lt`), and unbucketed query failure at most
`e⁻¹ + 1 / 3` (`toOuterMeasure_query_bitSampling_eq_none_le`). Word-RAM hash buckets, seed storage,
and native `O(n ^ (1 / c))` query running time remain open in #3361.

## Main results

* `Cslib.DataStructure.NearNeighbor.rho_one_sub_le`: parameter-exponent step
  `ρ(1 - a, 1 - c a) ≤ 1 / c`.
* `Cslib.DataStructure.NearNeighbor.toOuterMeasure_query_bitSampling_eq_none_le`: probabilistic
  query-failure step `≤ e⁻¹ + 1 / 3` on unbucketed `candidates` for bit sampling.
* `Cslib.DataStructure.NearNeighbor.numTables_bitSampling_lt`: table-count bound
  `L < n ^ (1 / c) / p₁ + 1`.

## References

* [P. Indyk, R. Motwani, *Approximate Nearest Neighbors: Towards Removing the Curse of
  Dimensionality*][IndykMotwani1998]
* [S. Har-Peled, P. Indyk, R. Motwani, *Approximate Nearest Neighbor: Towards Removing the Curse
  of Dimensionality*][HarPeledIndykMotwani2012], Section 3.2.1.
-/

public section

namespace Cslib.DataStructure.NearNeighbor

open Cslib.Probability

/-- Parameter-exponent step `ρ(1 - a, 1 - c a) ≤ 1 / c` (after [IndykMotwani1998] and
[HarPeledIndykMotwani2012], Section 3.2.1; #3361): for `0 < a` and `1 < c` with `c a < 1`,
`log (1 / (1 - a)) / log (1 / (1 - c a)) ≤ 1 / c`. -/
theorem rho_one_sub_le {a c : ℝ} (ha : 0 < a) (hc : 1 < c) (hca : c * a < 1) :
    rho (1 - a) (1 - c * a) ≤ 1 / c := by
  have hc0 : 0 < c := one_pos.trans hc
  have hb : 0 < 1 - c * a := by linarith
  have hw : 0 ≤ 1 - 1 / c := sub_nonneg.2 ((div_le_one hc0).2 hc.le)
  -- concavity of `log` between `1 - c a` and `1`
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 hb) (Set.mem_Ioi.2 one_pos)
    (one_div_pos.2 hc0).le hw (by ring)
  have hpt : 1 / c * (1 - c * a) + (1 - 1 / c) * 1 = 1 - a := by
    field_simp
    ring
  simp only [smul_eq_mul, hpt, Real.log_one, mul_zero, add_zero] at hconc
  have hlog : Real.log (1 - c * a) < 0 := Real.log_neg hb (by linarith [mul_pos hc0 ha])
  rw [rho, one_div (1 - a), one_div (1 - c * a), Real.log_inv, Real.log_inv, neg_div_neg_eq,
    div_le_iff_of_neg hlog]
  linarith

variable {κ : Type*} [Fintype κ] [Nonempty κ] {β : Type*} [DecidableEq β]

/-- Probabilistic query-failure step for bit sampling on unbucketed point-set filtering in Hamming
space (after [IndykMotwani1998] and [HarPeledIndykMotwani2012], Section 3.2.1; not a bucketed
sublinear near-neighbour data structure, #3361). On words of length `d = |κ|` with `0 < r`, `1 < c`,
`c r < d`, `p₁ = 1 - r / d`, `p₂ = 1 - c r / d`, `k = numHashes n p₂`, `L = numTables n p₁ p₂`, and
`T = 3 L`, if some `x₀ ∈ P` is within Hamming distance `r` of `q`, `query` returns `none` with
probability at most `e⁻¹ + 1 / 3`; any returned word is within distance `c r` (`query_eq_some`). -/
theorem toOuterMeasure_query_bitSampling_eq_none_le {r c : ℝ} (hr : 0 < r) (hc : 1 < c)
    (hcr : c * r < Fintype.card κ) {P : List (κ → β)} {q x₀ : κ → β} (hx₀ : x₀ ∈ P)
    (hnear : (hammingDist x₀ q : ℝ) ≤ r) :
    ((PMF.iid (PMF.iid (PMF.uniformOfFintype κ)
        (numHashes P.length (1 - c * r / Fintype.card κ)))
        (numTables P.length (1 - r / Fintype.card κ) (1 - c * r / Fintype.card κ))).toOuterMeasure
        {s | query (andHash (fun i (z : κ → β) => z i)
          (numHashes P.length (1 - c * r / Fintype.card κ)))
          (fun x y => c * r ≤ (hammingDist x y : ℝ)) s
          (3 * numTables P.length (1 - r / Fintype.card κ) (1 - c * r / Fintype.card κ)) P q =
            none}).toReal ≤ Real.exp (-1) + 1 / 3 := by
  have hd : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hc0 : 0 < c := one_pos.trans hc
  refine toOuterMeasure_query_numTables_eq_none_le (isLocalitySensitive_bitSampling r (c * r))
    (sub_pos.2 ((div_lt_one hd).2 hcr)) ?_ (by linarith [div_pos hr hd]) hx₀ hnear
  linarith [div_lt_div_of_pos_right (by nlinarith : r < c * r) hd]

/-- Parameter table-count step for bit sampling (#3361): `L < n ^ (1 / c) / (1 - r / d) + 1`. -/
theorem numTables_bitSampling_lt {r c d : ℝ} (hr : 0 < r) (hc : 1 < c) (hcr : c * r < d)
    {n : ℕ} (hn : 0 < n) :
    (numTables n (1 - r / d) (1 - c * r / d) : ℝ) < (n : ℝ) ^ (1 / c) / (1 - r / d) + 1 := by
  have hc0 : 0 < c := one_pos.trans hc
  have hd : 0 < d := by nlinarith
  have hp₁ : 0 < 1 - r / d := sub_pos.2 ((div_lt_one hd).2 (by nlinarith))
  have hρ : rho (1 - r / d) (1 - c * r / d) ≤ 1 / c := by
    simpa only [← mul_div_assoc] using
      rho_one_sub_le (div_pos hr hd) hc (mul_div_assoc c r d ▸ (div_lt_one hd).2 hcr)
  have hpow : (n : ℝ) ^ rho (1 - r / d) (1 - c * r / d) ≤ (n : ℝ) ^ (1 / c) :=
    Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hn) hρ
  have := div_le_div_of_nonneg_right hpow hp₁.le
  linarith [numTables_lt n (p₂ := 1 - c * r / d) hp₁]

end Cslib.DataStructure.NearNeighbor
