/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PropertyTesting.Distribution.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.PropertyTesting.Distribution.ClosenessLowerBound.PairedLowerBound
import CslibFrontier.Computability.PropertyTesting.Distribution.UniformityOddLowerBound
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chan–Diakonikolas–Valiant–Valiant optimal closeness testing lower bound

This module proves the **Chan–Diakonikolas–Valiant–Valiant** matching sample-complexity lower bound
`Ω(max(n ^ (2 / 3) * ε ^ (-4 / 3), √n * ε ^ (-2)))` for testing closeness of two unknown
distributions over any finite domain `α` of size `n ≥ 2` (`IsClosenessTester`)
[ChanDiakonikolasValiantValiant2014, Paninski2008], matching the optimal flattening-based upper
bound (`Cslib.DistributionTesting.exists_isClosenessTester_closenessFlatteningTester`).

## Proof overview

The internal construction is decomposed under
`CslibFrontier/Computability/PropertyTesting/Distribution/ClosenessLowerBound/`:

1. **`ClosenessLowerBound.Poissonization` (Poissonization and fixed-sample coupling):**
   Independent coordinatewise Poisson counts with rates `k * w a` have the exact law of the
   empirical histogram of `N ~ Poisson(k * ∑ w)` i.i.d. draws from the normalized distribution
   `w / ∑ w`. Unwrapping the first `k'` samples from a uniformly random ordering of the type class
   couples any fixed-sample closeness tester `T` to a histogram-level rule whose acceptance
   probability agrees with `acceptProb₂ T` up to Chebyshev lower-tail probability
   `4 / (k * ∑ w₁) + 4 / (k * ∑ w₂)`.
2. **`ClosenessLowerBound.SinglePairHellinger` (Closed-form single-pair Hellinger/χ² bound):**
   Under independent Poissonization with rate `k` on the paired heavy–light prior (`none` with
   probability `r = k / (2 m)` placing weight `a = 1 / k` on both elements, `some σ` with
   probability `(1 - r) / 2` placing weight `ℓ = 4 ε / m` on `(j, σ)` and either the same or
   flipped element in `w₂`), the heavy component cancels identically in `P₀ - P₁` and the remaining
   cross-collision ratio factors pointwise into two identical `ℕ × ℕ` factors, yielding
   `2 * hellingerSq P₀ P₁ ≤ 220 * δ ^ 4 / r` for `δ = k * ℓ ≥ 0`, and hence
   `2 * hellingerSq (piFin P₀) (piFin P₁) ≤ 220 * m * δ ^ 4 / r` by subadditivity over `piFin`.
3. **`ClosenessLowerBound.PairedLowerBound` (Chebyshev concentration and paired-domain bound):**
   On the heavy-count event `k / 4 ≤ H(z) ≤ 3 k / 4` (probability `≥ 1 - 8 / k`), the common total
   weight lies in `[1 / 2, 5 / 2]` and under `H₁` the normalized distributions satisfy
   `dist p₁ p₂ ≥ ε`. Comparing the resulting acceptance gap `> 3 / 10` against `√(2 * h²) < 1 / 10`
   forces `m ^ 2 ≤ 10 ^ 10 * k' ^ 3 * ε ^ 4` on `Fin m × Bool` (with `k' < 2000` discharged by
   `card_le_of_isClosenessTester`).
4. **Domain transport and unified `max` form (this module):**
   Restricting along an embedding `Fin (n / 2) × Bool ↪ α` yields `card_sq_le_of_isClosenessTester`
   for all `n ≥ 2` (even and odd), and combining with `card_le_of_isClosenessTester` gives
   `max_le_of_isClosenessTester`.

## Main results

* `Cslib.DistributionTesting.card_sq_le_of_isClosenessTester`:
  `(Fintype.card α : ℝ) ^ 2 ≤ 9 * 10 ^ 10 * k ^ 3 * ε ^ 4` for all `2 ≤ Fintype.card α` and
  `ε ≤ 1 / 4`.
* `Cslib.DistributionTesting.max_le_of_isClosenessTester`:
  `max ((Fintype.card α : ℝ) ^ (2 / 3 : ℝ) / ε ^ (4 / 3 : ℝ)) (Real.sqrt (Fintype.card α) / ε ^ 2)
    ≤ 4500 * k` for all `2 ≤ Fintype.card α` and `ε ≤ 1 / 4`.

## References

* [S.-O. Chan, I. Diakonikolas, G. Valiant, and P. Valiant, *Optimal Algorithms for Testing
  Closeness of Discrete Distributions*][ChanDiakonikolasValiantValiant2014]
* [L. Paninski, *A coincidence-based test for uniformity given very sparsely sampled discrete
  data*][Paninski2008]
* [C. L. Canonne, *A Survey on Distribution Testing: Your Data is Big. But is it
  Blue?*][Canonne2020]
* [C. L. Canonne, *Topics and Techniques in Distribution Testing*][Canonne2022]
-/

public section

namespace Cslib.DistributionTesting

open Cslib.Probability.PMF
open scoped Cslib.Probability.PMF

private theorem pos_of_isClosenessTester {α : Type*} [Fintype α] [Nonempty α] {k : ℕ}
    {T : (Fin k → α) → (Fin k → α) → PMF Bool} {ε : ℝ} (hT : IsClosenessTester T ε) :
    0 < ε := by
  by_contra h
  push Not at h
  let p : PMF α := PMF.pure (Classical.arbitrary α)
  linarith [hT.accept p, hT.reject p p (by simpa [dist_self] using h)]

private theorem isClosenessTester_comap_embedding {α β : Type*} [Fintype α] [Fintype β]
    {k : ℕ} {T : (Fin k → β) → (Fin k → β) → PMF Bool} {ε : ℝ}
    (hT : IsClosenessTester T ε) (e : α ↪ β) :
    IsClosenessTester (fun x y => T (fun i => e (x i)) (fun i => e (y i))) ε where
  accept p := by
    simpa only [acceptProb₂_eq, iid_map, PMF.bind_map, Function.comp_def] using hT.accept (p.map e)
  reject p q hpq := by
    simpa only [acceptProb₂_eq, iid_map, PMF.bind_map, Function.comp_def] using
      hT.reject (p.map e) (q.map e) (by rwa [dist_map_of_injective p q e.injective])

/-- **Chan–Diakonikolas–Valiant–Valiant closeness testing lower bound (`n ^ (2 / 3)`)**:
on any finite domain `α` of size `n ≥ 2` (even or odd), every `k`-sample closeness tester with
proximity `ε ≤ 1 / 4` satisfies `n ^ 2 ≤ 9 * 10 ^ 10 * k ^ 3 * ε ^ 4`
[ChanDiakonikolasValiantValiant2014]. -/
theorem card_sq_le_of_isClosenessTester {α : Type*} [Fintype α] (h2 : 2 ≤ Fintype.card α)
    {k : ℕ} {T : (Fin k → α) → (Fin k → α) → PMF Bool} {ε : ℝ}
    (hT : IsClosenessTester T ε) (hε1 : ε ≤ 1 / 4) :
    (Fintype.card α : ℝ) ^ 2 ≤ (9 * 10 ^ 10 : ℝ) * (k : ℝ) ^ 3 * ε ^ 4 := by
  set m := Fintype.card α / 2
  have hcard_le : Fintype.card (Fin m × Bool) ≤ Fintype.card α := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega
  let e : Fin m × Bool ↪ α :=
    (Fintype.equivFin (Fin m × Bool)).toEmbedding.trans
      ((Fin.castLEEmb hcard_le).trans (Fintype.equivFin α).symm.toEmbedding)
  have hprod := ClosenessLowerBound.Internal.card_sq_le_of_isClosenessTester_prod
    (isClosenessTester_comap_embedding hT e) hε1
  have hn_le_3m : (Fintype.card α : ℝ) ≤ 3 * (m : ℝ) := by
    exact_mod_cast (by omega : Fintype.card α ≤ 3 * m)
  calc (Fintype.card α : ℝ) ^ 2
      ≤ (3 * (m : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hn_le_3m 2
    _ = 9 * (m : ℝ) ^ 2 := by ring
    _ ≤ (9 * 10 ^ 10 : ℝ) * (k : ℝ) ^ 3 * ε ^ 4 := by linarith

/-- **Matching optimal closeness testing lower bound (`Ω(max(n ^ (2/3) / ε ^ (4/3), √n / ε²))`)**:
on any finite domain `α` of size `n ≥ 2` (even or odd), every `k`-sample closeness tester with
proximity `ε ≤ 1 / 4` satisfies `max (n ^ (2 / 3) / ε ^ (4 / 3)) (√n / ε ^ 2) ≤ 4500 * k`,
matching `Cslib.DistributionTesting.exists_isClosenessTester_closenessFlatteningTester` up to a
universal constant [ChanDiakonikolasValiantValiant2014, Paninski2008]. -/
theorem max_le_of_isClosenessTester {α : Type*} [Fintype α] (h2 : 2 ≤ Fintype.card α)
    {k : ℕ} {T : (Fin k → α) → (Fin k → α) → PMF Bool} {ε : ℝ}
    (hT : IsClosenessTester T ε) (hε1 : ε ≤ 1 / 4) :
    max ((Fintype.card α : ℝ) ^ (2 / 3 : ℝ) / ε ^ (4 / 3 : ℝ))
        (Real.sqrt (Fintype.card α) / ε ^ 2) ≤ 4500 * (k : ℝ) := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hε0 : 0 < ε := pos_of_isClosenessTester hT
  have le_of_pow_le {x y : ℝ} {n : ℕ} (hn : n ≠ 0) (hy : 0 ≤ y) (h : x ^ n ≤ y ^ n) : x ≤ y := by
    by_contra hlt
    push Not at hlt
    linarith [pow_lt_pow_left₀ hlt hy hn]
  refine max_le (le_of_pow_le (n := 3) (by decide) (by positivity) ?_)
    (le_of_pow_le (n := 2) (by decide) (by positivity) ?_)
  · have hsq := card_sq_le_of_isClosenessTester h2 hT hε1
    rw [div_pow, ← Real.rpow_natCast ((Fintype.card α : ℝ) ^ _),
      ← Real.rpow_natCast (ε ^ _), ← Real.rpow_mul (Nat.cast_nonneg _),
      ← Real.rpow_mul hε0.le, show (2 / 3 : ℝ) * (3 : ℕ) = (2 : ℕ) by norm_num,
      show (4 / 3 : ℝ) * (3 : ℕ) = (4 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast,
      div_le_iff₀ (pow_pos hε0 4)]
    have : (0 : ℝ) ≤ (k : ℝ) ^ 3 * ε ^ 4 := by positivity
    nlinarith
  · have hunif := card_le_of_isClosenessTester h2 hT (by linarith)
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, show (2 * 2 : ℕ) = 4 by norm_num,
      div_le_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ (k : ℝ) ^ 2 * ε ^ 4 := by positivity
    nlinarith

end Cslib.DistributionTesting
