/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Congestion.Polynomial
public import CslibFrontier.GameTheory.Congestion.Weighted
public import CslibFrontier.GameTheory.Strategic.Nash
public import CslibFrontier.GameTheory.Strategic.SinkEquilibrium
import CslibFrontier.GameTheory.Strategic.SmoothHierarchy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Price of anarchy of weighted polynomial atomic congestion games

Following [AwerbuchAzarEpstein2005], [GoemansMirrokniVetta2005], and
[AlandDumraufGairingMonienSchoppmann2006] (surveyed in [Roughgarden2007Routing], §18.4.2 Remark
18.26, p. 477, and §18.6.2, p. 482), this module extends the degree-`d` polynomial smoothness and
price-of-anarchy theory of `CslibFrontier.GameTheory.Congestion.Polynomial` to **weighted** atomic
congestion games (`Cslib.GameTheory.WeightedCongestionGame`) across all three equilibrium notions
named in Remark 18.26:

1. **Pure Nash equilibria (`socialCost_le_of_isPureNash_hasPolynomialLatencies`)**: whenever a
   weighted degree-`d` polynomial congestion game (`d ≥ 1`, nonnegative weights and coefficients)
   admits a pure Nash equilibrium `s`, its social cost is at most
   `polynomialRoot d ^ (d + 1) * socialCost s' ≤ (d + 1) ^ (d + 1) * socialCost s'`, where
   `φ_d = polynomialRoot d` is the unique positive root of `φ ^ (d + 1) = (1 + φ) ^ d`
   (recovering `(3 + √5) / 2` at `d = 1`, Theorem 18.23).
2. **Mixed Nash, correlated, and coarse correlated equilibria
   (`expected_socialCost_le_of_isMixedNash_hasPolynomialLatencies`,
   `expected_socialCost_le_of_hasPolynomialLatencies`,
   `expected_socialCost_le_succ_pow_of_hasPolynomialLatencies`)**: by `(λ_d, μ_d)`-smoothness
   (`isSmooth_of_hasPolynomialLatencies`), the exact same `φ_d ^ (d + 1) ≤ (d + 1) ^ (d + 1)`
   bound holds across mixed Nash, correlated, and coarse correlated equilibria.
3. **Sink equilibria (`hasBoundedUnilateralExternality_of_hasPolynomialLatencies`,
   `isSmooth_sink_of_hasPolynomialLatencies`,
   `expected_socialCost_le_of_isBestResponseStationary_hasPolynomialLatencies`,
   `exists_sinkEquilibrium_and_stationary_socialCost_le_hasPolynomialLatencies`)**: every weighted
   degree-`d` polynomial congestion game has unilateral externality constant `α = d + 1` and is
   `((4 d + 5) ^ d, 1 / (2 (d + 1)))`-smooth, so every sink equilibrium (which always exists even
   when pure Nash equilibria do not, as in `gmvGame`) supports a best-response stationary
   distribution with expected social cost at most `2 * (d + 1) * (4 d + 5) ^ d = d^{O(d)}` times
   any benchmark profile `s'`.

## Main definitions

* `Cslib.GameTheory.WeightedCongestionGame.HasPolynomialLatencies`: nonnegative real polynomial
  latencies `latency e x = ∑ j ∈ range (d + 1), c e j * x ^ j` of degree at most `d`.

## Main results

* `Cslib.GameTheory.WeightedCongestionGame.HasAffineLatencies.hasPolynomialLatencies_one`: affine
  latencies are degree-`1` polynomial latencies.
* `Cslib.GameTheory.WeightedCongestionGame.isSmooth_of_hasPolynomialLatencies`: weighted degree-`d`
  polynomial congestion games are `(polynomialSmoothLam d, polynomialSmoothMu d)`-smooth.
* `WeightedCongestionGame.socialCost_le_of_isPureNash_hasPolynomialLatencies`,
  `WeightedCongestionGame.expected_socialCost_le_of_isMixedNash_hasPolynomialLatencies`,
  `WeightedCongestionGame.expected_socialCost_le_of_hasPolynomialLatencies`,
  `WeightedCongestionGame.expected_socialCost_le_succ_pow_of_hasPolynomialLatencies`:
  `φ_d ^ (d + 1) ≤ (d + 1) ^ (d + 1)` robust price-of-anarchy bounds (Remark 18.26 ways 1 & 2).
* `WeightedCongestionGame.hasBoundedUnilateralExternality_of_hasPolynomialLatencies`:
  weighted degree-`d` polynomial congestion games have bounded unilateral externality `d + 1`.
* `WeightedCongestionGame.isSmooth_sink_of_hasPolynomialLatencies`,
  `expected_socialCost_le_of_isBestResponseStationary_hasPolynomialLatencies`,
  `exists_sinkEquilibrium_and_stationary_socialCost_le_hasPolynomialLatencies`:
  unconditional sink-equilibrium existence and `2 * (d + 1) * (4 d + 5) ^ d = d^{O(d)}` expected
  social-cost bound (Remark 18.26 way 3).
* `Cslib.GameTheory.WeightedCongestionGame.hasPolynomialLatencies_gmvGame`: `gmvGame` (Example
  18.7) has nonnegative degree-`2` polynomial latencies.

## References

* [S. Aland, D. Dumrauf, M. Gairing, B. Monien, and F. Schoppmann, *Exact Price of Anarchy for
  Polynomial Congestion Games*][AlandDumraufGairingMonienSchoppmann2006]
* [B. Awerbuch, Y. Azar, and L. Epstein, *The Price of Routing Unsplittable
  Flow*][AwerbuchAzarEpstein2005]
* [M. X. Goemans, V. S. Mirrokni, and A. Vetta, *Sink Equilibria and
  Convergence*][GoemansMirrokniVetta2005]
* [T. Roughgarden, *Routing Games*][Roughgarden2007Routing], §18.4.2 Remark 18.26, p. 477, and
  §18.6.2, p. 482
-/

public noncomputable section

open Finset

namespace Cslib.GameTheory.WeightedCongestionGame

section PolynomialLatencies

variable {ι : Type*} {S : ι → Type*} {E : Type*}

/-- `W` has **nonnegative polynomial latencies of degree at most `d`**: every latency has the form
`latency e x = ∑ j ∈ range (d + 1), c e j * x ^ j` with `c e j ≥ 0`
([Roughgarden2007Routing], §18.4.2, p. 477; [AwerbuchAzarEpstein2005];
[AlandDumraufGairingMonienSchoppmann2006]). -/
@[expose] def HasPolynomialLatencies (W : WeightedCongestionGame ι S E) (d : ℕ) : Prop :=
  ∃ c : E → ℕ → ℝ, (∀ e j, 0 ≤ c e j) ∧
    ∀ e x, W.latency e x = ∑ j ∈ range (d + 1), c e j * x ^ j

/-- Every weighted affine congestion game has degree-`1` polynomial latencies. -/
theorem HasAffineLatencies.hasPolynomialLatencies_one {W : WeightedCongestionGame ι S E}
    (h : W.HasAffineLatencies) : W.HasPolynomialLatencies 1 := by
  obtain ⟨a, b, ha, hb, hl⟩ := h
  refine ⟨fun e j => if j = 0 then b e else if j = 1 then a e else 0,
    fun e j => by dsimp only; split_ifs <;> simp [ha e, hb e], fun e x => ?_⟩
  rw [hl]
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, ↓reduceIte,
    Nat.one_ne_zero]
  ring

/-- Polynomial latencies with nonnegative coefficients are nondecreasing on `[0, ∞)`. -/
theorem HasPolynomialLatencies.monotoneOn_latency {W : WeightedCongestionGame ι S E} {d : ℕ}
    (h : W.HasPolynomialLatencies d) (e : E) : MonotoneOn (W.latency e) (Set.Ici 0) := by
  obtain ⟨c, hc, hl⟩ := h
  intro x hx y _ hxy
  rw [hl, hl]
  gcongr
  exact hc e _

/-- Nonnegative weights and nonnegative polynomial latencies give nonnegative social cost. -/
theorem HasPolynomialLatencies.socialCost_nonneg [Fintype ι] [DecidableEq E]
    {W : WeightedCongestionGame ι S E} {d : ℕ} (h : W.HasPolynomialLatencies d)
    (hw : ∀ i, 0 ≤ W.weight i) (s : ∀ i, S i) : 0 ≤ W.toCostGame.socialCost s := by
  obtain ⟨c, hc, hl⟩ := h
  refine sum_nonneg fun i _ => mul_nonneg (hw i) (sum_nonneg fun e _ => ?_)
  rw [hl]
  exact sum_nonneg fun j _ => mul_nonneg (hc e j) (pow_nonneg (W.load_nonneg hw s e) j)

end PolynomialLatencies

/-! ### Real-load smoothness driver and `(λ_d, μ_d)`-smoothness (Remark 18.26 ways 1 & 2) -/

section Smoothness

variable {ι : Type*} {S : ι → Type*} {E : Type*} [Fintype ι] [DecidableEq E]
  {W : WeightedCongestionGame ι S E}

private theorem sum_weight_mul_sum_resources_of_subset {U : Finset E} (t : ∀ i, S i)
    (ht : ∀ i, W.resources i (t i) ⊆ U) (f : E → ℝ) :
    ∑ i, W.weight i * ∑ e ∈ W.resources i (t i), f e = ∑ e ∈ U, W.load t e * f e := by
  simp only [load, sum_mul, sum_filter, ite_mul, zero_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [sum_ite_mem, inter_eq_right.2 (ht i)]

variable [DecidableEq ι]

private theorem isSmooth_of_real_latency_bound {lam μ : ℝ}
    (hw : ∀ i, 0 ≤ W.weight i)
    (hmono : ∀ e, MonotoneOn (W.latency e) (Set.Ici 0))
    (he : ∀ (e : E) (x z : ℝ), 0 ≤ x → 0 ≤ z →
      x * W.latency e (z + x) ≤ lam * (x * W.latency e x) + μ * (z * W.latency e z)) :
    W.toCostGame.IsSmooth lam μ := by
  intro s s'
  let U := univ.biUnion fun i => W.resources i (s i) ∪ W.resources i (s' i)
  have hsU (i) : W.resources i (s i) ⊆ U := fun _ h =>
    mem_biUnion.2 ⟨i, mem_univ i, mem_union_left _ h⟩
  have hs'U (i) : W.resources i (s' i) ⊆ U := fun _ h =>
    mem_biUnion.2 ⟨i, mem_univ i, mem_union_right _ h⟩
  calc ∑ i, W.toCostGame.cost i (Function.update s i (s' i))
      ≤ ∑ i, W.weight i * ∑ e ∈ W.resources i (s' i), W.latency e (W.load s e + W.load s' e) :=
        sum_le_sum fun i _ => by
          rw [toCostGame_cost, unitCost, Function.update_self]
          exact mul_le_mul_of_nonneg_left (sum_le_sum fun e he_mem =>
            hmono e (W.load_nonneg hw _ e)
              (add_nonneg (W.load_nonneg hw s e) (W.load_nonneg hw s' e))
              ((W.load_update_le (hw i) (s' i) e).trans (by
                have hle : W.weight i ≤ W.load s' e :=
                  single_le_sum (fun j _ => hw j) (mem_filter.2 ⟨mem_univ i, he_mem⟩)
                linarith)))
            (hw i)
    _ = ∑ e ∈ U, W.load s' e * W.latency e (W.load s e + W.load s' e) :=
        sum_weight_mul_sum_resources_of_subset s' hs'U _
    _ ≤ ∑ e ∈ U, (lam * (W.load s' e * W.latency e (W.load s' e)) +
          μ * (W.load s e * W.latency e (W.load s e))) :=
        sum_le_sum fun e _ => he e (W.load s' e) (W.load s e)
          (W.load_nonneg hw s' e) (W.load_nonneg hw s e)
    _ = lam * W.toCostGame.socialCost s' + μ * W.toCostGame.socialCost s := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum,
          ← sum_weight_mul_sum_resources_of_subset s' hs'U,
          ← sum_weight_mul_sum_resources_of_subset s hsU]
        rfl

private theorem isSmooth_of_monomial_bound {d : ℕ} {lam μ : ℝ}
    (hw : ∀ i, 0 ≤ W.weight i) (h : W.HasPolynomialLatencies d)
    (hmono_bound : ∀ j ≤ d, ∀ x z : ℝ, 0 ≤ x → 0 ≤ z →
      x * (z + x) ^ j ≤ lam * x ^ (j + 1) + μ * z ^ (j + 1)) :
    W.toCostGame.IsSmooth lam μ := by
  refine isSmooth_of_real_latency_bound hw h.monotoneOn_latency fun e x z hx hz => ?_
  obtain ⟨c, hc, hl⟩ := h
  rw [hl, hl, hl, mul_sum, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hbase := hmono_bound j (Nat.lt_succ_iff.1 (mem_range.1 hj)) x z hx hz
  rw [pow_succ', pow_succ'] at hbase
  nlinarith [mul_le_mul_of_nonneg_left hbase (hc e j)]

/-- **Weighted degree-`d` polynomial congestion games are `(λ_d, μ_d)`-smooth**
([AwerbuchAzarEpstein2005]; [AlandDumraufGairingMonienSchoppmann2006]; [Roughgarden2007Routing],
Remark 18.26, p. 477): reuses the real polynomial smoothness parameters `polynomialSmoothLam d` and
`polynomialSmoothMu d` of `CslibFrontier.GameTheory.Congestion.Polynomial`. -/
theorem isSmooth_of_hasPolynomialLatencies {d : ℕ} (hw : ∀ i, 0 ≤ W.weight i)
    (h : W.HasPolynomialLatencies d) :
    W.toCostGame.IsSmooth (CongestionGame.polynomialSmoothLam d)
      (CongestionGame.polynomialSmoothMu d) :=
  isSmooth_of_monomial_bound hw h fun j hjd x z hx hz =>
    (CongestionGame.mul_add_pow_le_polynomialSmooth j hx hz).trans (by
      have := CongestionGame.polynomialSmoothLam_mono hjd
      have := CongestionGame.polynomialSmoothMu_mono hjd
      gcongr)

/-- **Pure Nash price of anarchy `φ_d ^ (d + 1)` for weighted degree-`d` polynomial congestion
games** ([Roughgarden2007Routing], Remark 18.26, way 1, p. 477). -/
theorem socialCost_le_of_isPureNash_hasPolynomialLatencies {d : ℕ}
    (hw : ∀ i, 0 ≤ W.weight i) (h : W.HasPolynomialLatencies d)
    {s : ∀ i, S i} (hs : W.toCostGame.IsPureNash s) (s' : ∀ i, S i) :
    W.toCostGame.socialCost s ≤
      CongestionGame.polynomialRoot d ^ (d + 1) * W.toCostGame.socialCost s' := by
  simpa only [CongestionGame.polynomialSmoothRatio_eq d] using
    (isSmooth_of_hasPolynomialLatencies hw h).socialCost_le_of_isPureNash
      (CongestionGame.polynomialSmoothMu_lt_one d) hs s'

/-- **Mixed Nash price of anarchy `φ_d ^ (d + 1)` for weighted degree-`d` polynomial congestion
games** ([AwerbuchAzarEpstein2005]; [Roughgarden2007Routing], Remark 18.26, way 2, p. 477). -/
theorem expected_socialCost_le_of_isMixedNash_hasPolynomialLatencies [∀ i, Fintype (S i)]
    {d : ℕ} (hw : ∀ i, 0 ≤ W.weight i) (h : W.HasPolynomialLatencies d)
    {p : ∀ i, S i → ℝ} (hp : W.toCostGame.IsMixedNash p) (s' : ∀ i, S i) :
    ∑ s, productWeight p s * W.toCostGame.socialCost s ≤
      CongestionGame.polynomialRoot d ^ (d + 1) * W.toCostGame.socialCost s' := by
  simpa only [CongestionGame.polynomialSmoothRatio_eq d] using
    (isSmooth_of_hasPolynomialLatencies hw h).expected_socialCost_le_of_isMixedNash
      (CongestionGame.polynomialSmoothMu_lt_one d) hp s'

/-- **Coarse correlated price of anarchy `φ_d ^ (d + 1)` for weighted degree-`d` polynomial
congestion games**. -/
theorem expected_socialCost_le_of_hasPolynomialLatencies {d : ℕ}
    (hw : ∀ i, 0 ≤ W.weight i) (h : W.HasPolynomialLatencies d)
    {σ : Convexity.StdSimplex ℝ (∀ i, S i)} (hσ : W.toCostGame.IsCoarseCorrelatedEquilibrium σ)
    (s' : ∀ i, S i) :
    σ.weights.sum (fun s w => w * W.toCostGame.socialCost s) ≤
      CongestionGame.polynomialRoot d ^ (d + 1) * W.toCostGame.socialCost s' := by
  simpa only [CongestionGame.polynomialSmoothRatio_eq d] using
    (isSmooth_of_hasPolynomialLatencies hw h).expected_socialCost_le
      (CongestionGame.polynomialSmoothMu_lt_one d) hσ s'

/-- **Explicit closed-form `(d + 1) ^ (d + 1)` (`d^{O(d)}`) robust price of anarchy for weighted
degree-`d` polynomial congestion games** ([AwerbuchAzarEpstein2005]; [Roughgarden2007Routing],
Remark 18.26, p. 477). -/
theorem expected_socialCost_le_succ_pow_of_hasPolynomialLatencies {d : ℕ} (hd : 1 ≤ d)
    (hw : ∀ i, 0 ≤ W.weight i) (h : W.HasPolynomialLatencies d)
    {σ : Convexity.StdSimplex ℝ (∀ i, S i)} (hσ : W.toCostGame.IsCoarseCorrelatedEquilibrium σ)
    (s' : ∀ i, S i) :
    σ.weights.sum (fun s w => w * W.toCostGame.socialCost s) ≤
      ((d : ℝ) + 1) ^ (d + 1) * W.toCostGame.socialCost s' := by
  refine (expected_socialCost_le_of_hasPolynomialLatencies hw h hσ s').trans ?_
  have := CongestionGame.polynomialRoot_pos d
  have := CongestionGame.polynomialRoot_lt_succ hd
  have := h.socialCost_nonneg hw s'
  gcongr

end Smoothness

/-! ### Unilateral externality, small-`μ` smoothness, and sink PoA (Remark 18.26 way 3) -/

section SinkPoA

variable {ι : Type*} {S : ι → Type*} {E : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq E]
  {W : WeightedCongestionGame ι S E}

/-- **Bounded unilateral externality `α = d + 1` for weighted degree-`d` polynomial congestion
games**: when player `i` switches from `s i` to `a`, total social cost changes by at most
`(d + 1) * cost i (update s i a) - cost i s`. -/
theorem hasBoundedUnilateralExternality_of_hasPolynomialLatencies {d : ℕ}
    (hw : ∀ i, 0 ≤ W.weight i) (h : W.HasPolynomialLatencies d) :
    W.toCostGame.HasBoundedUnilateralExternality ((d : ℝ) + 1) := by
  obtain ⟨c, hc, hl⟩ := h
  intro s i a
  set s' := Function.update s i a
  let U := univ.biUnion fun j => W.resources j (s j) ∪ W.resources j (s' j)
  have hsU (j) : W.resources j (s j) ⊆ U := fun _ h =>
    mem_biUnion.2 ⟨j, mem_univ j, mem_union_left _ h⟩
  have hs'U (j) : W.resources j (s' j) ⊆ U := fun _ h =>
    mem_biUnion.2 ⟨j, mem_univ j, mem_union_right _ h⟩
  have hcost (t : ∀ j, S j) (ht : W.resources i (t i) ⊆ U) :
      W.weight i * ∑ e ∈ W.resources i (t i), W.latency e (W.load t e) =
        ∑ e ∈ U, (if e ∈ W.resources i (t i) then W.weight i else 0) *
          W.latency e (W.load t e) := by
    simp only [ite_mul, zero_mul, sum_ite_mem, inter_eq_right.2 ht, mul_sum]
  simp only [CostGame.socialCost, toCostGame_cost, unitCost]
  rw [sum_weight_mul_sum_resources_of_subset s' hs'U, sum_weight_mul_sum_resources_of_subset s hsU,
    hcost s' (hs'U i), hcost s (hsU i), ← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun e _ => ?_
  have hwi := hw i
  have hls := W.load_nonneg hw s e
  have hls' := W.load_nonneg hw s' e
  simp only [show s' i = a from Function.update_self i a s, hl, mul_sum, ← mul_assoc,
    ← sum_sub_distrib]
  refine sum_le_sum fun j hj => ?_
  have hjd : (j : ℝ) ≤ d := Nat.cast_le.2 (Nat.lt_succ_iff.1 (mem_range.1 hj))
  suffices hmon : W.load s' e ^ (j + 1) - W.load s e ^ (j + 1) ≤
      ((d : ℝ) + 1) * (if e ∈ W.resources i a then W.weight i else 0) * W.load s' e ^ j -
        (if e ∈ W.resources i (s i) then W.weight i else 0) * W.load s e ^ j by
    rw [pow_succ', pow_succ'] at hmon
    nlinarith [mul_le_mul_of_nonneg_left hmon (hc e j)]
  by_cases ha_mem : e ∈ W.resources i a <;> by_cases hs_mem : e ∈ W.resources i (s i) <;>
    simp only [s', W.load_update s i a e, ha_mem, hs_mem, ↓reduceIte, add_zero, sub_zero,
      add_sub_cancel_right, sub_self, mul_zero, zero_mul, zero_sub, le_refl] at hls' ⊢
  · linarith [show 0 ≤ (d : ℝ) * (W.weight i * W.load s e ^ j) by positivity]
  · have habs := (le_abs_self _).trans
      (abs_pow_sub_pow_le (a := W.load s e + W.weight i) (b := W.load s e) (n := j + 1))
    rw [add_sub_cancel_left, abs_of_nonneg hwi, abs_of_nonneg (add_nonneg hls hwi),
      abs_of_nonneg hls, max_eq_left (by linarith), Nat.add_sub_cancel, Nat.cast_add,
      Nat.cast_one] at habs
    nlinarith [mul_nonneg hwi (pow_nonneg (add_nonneg hls hwi) j)]
  · rw [pow_succ', pow_succ']
    nlinarith [pow_le_pow_left₀ hls' (by linarith : W.load s e - W.weight i ≤ W.load s e) j]

/-- Elementary real monomial inequality with small `μ = 1 / (2 * (d + 1))` tailored to sink
equilibria (where `α = d + 1` requires `α * μ < 1`). -/
theorem mul_add_pow_le_sinkSmooth {j d : ℕ} (hjd : j ≤ d) {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    x * (z + x) ^ j ≤
      (4 * (d : ℝ) + 5) ^ d * x ^ (j + 1) + (1 / (2 * ((d : ℝ) + 1))) * z ^ (j + 1) := by
  rcases le_or_gt z ((4 * (d : ℝ) + 4) * x) with hzx | hzx
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    have h1 : (z + x) ^ j ≤ (4 * (d : ℝ) + 5) ^ d * x ^ j := by
      refine (pow_le_pow_left₀ (by positivity)
        (by linarith : z + x ≤ (4 * (d : ℝ) + 5) * x) j).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hjd) (by positivity)
    rw [pow_succ']
    nlinarith [mul_le_mul_of_nonneg_left h1 hx]
  · set u : ℝ := 1 / (4 * ((d : ℝ) + 1))
    have hu_pos : 0 < u := by positivity
    have hu_le : u ≤ 1 / 4 := (div_le_div_iff₀ (by positivity) (by norm_num)).2 (by linarith)
    have hju : (j : ℝ) * u ≤ 1 / 4 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [Nat.cast_le (α := ℝ).2 hjd]
    have h1pu : (1 + u) ^ j ≤ 2 := by
      have hbern : 1 / 2 ≤ (1 - u) ^ j := by
        simpa [sub_eq_add_neg, mul_neg] using
          (show (1 / 2 : ℝ) ≤ 1 + (j : ℝ) * (-u) by linarith).trans
            (one_add_mul_le_pow (by linarith) j)
      have hprod : (1 - u) ^ j * (1 + u) ^ j ≤ 1 := by
        rw [← mul_pow]
        exact pow_le_one₀ (by nlinarith) (by nlinarith)
      nlinarith [pow_nonneg (show 0 ≤ 1 + u by positivity) j]
    have hzx_le : x ≤ u * z := by
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    have hpow : (z + x) ^ j ≤ 2 * z ^ j :=
      (pow_le_pow_left₀ (by positivity) (by linarith : z + x ≤ (1 + u) * z) j).trans <| by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right h1pu (by positivity)
    have hmul : (u * z) * (2 * z ^ j) = 1 / (2 * ((d : ℝ) + 1)) * z ^ (j + 1) := by
      rw [pow_succ']
      dsimp only [u]
      field_simp
      ring
    linarith [mul_le_mul hzx_le hpow (by positivity) (by positivity),
      show 0 ≤ (4 * (d : ℝ) + 5) ^ d * x ^ (j + 1) by positivity]

/-- **Small-`μ` smoothness for weighted degree-`d` polynomial congestion games**: every weighted
degree-`d` polynomial congestion game is `((4 d + 5) ^ d, 1 / (2 (d + 1)))`-smooth, ensuring
`(d + 1) * μ = 1 / 2 < 1` for sink-equilibrium analysis. -/
theorem isSmooth_sink_of_hasPolynomialLatencies {d : ℕ} (hw : ∀ i, 0 ≤ W.weight i)
    (h : W.HasPolynomialLatencies d) :
    W.toCostGame.IsSmooth ((4 * (d : ℝ) + 5) ^ d) (1 / (2 * ((d : ℝ) + 1))) :=
  isSmooth_of_monomial_bound hw h fun _ hjd _ _ hx hz => mul_add_pow_le_sinkSmooth hjd hx hz

/-- **Price of anarchy `2 * (d + 1) * (4 d + 5) ^ d = d^{O(d)}` for sink equilibria of weighted
degree-`d` polynomial congestion games** ([GoemansMirrokniVetta2005]; [Roughgarden2007Routing],
Remark 18.26, way 3, p. 477): every stationary distribution `π` of a best-response Markov chain has
expected social cost at most `2 * (d + 1) * (4 d + 5) ^ d` times the social cost of every profile
`s'`. -/
theorem expected_socialCost_le_of_isBestResponseStationary_hasPolynomialLatencies
    [Nonempty ι] [∀ i, Fintype (S i)] {d : ℕ}
    (hw : ∀ i, 0 ≤ W.weight i) (h : W.HasPolynomialLatencies d)
    {br : (∀ j, S j) → ∀ i, S i} (hbr : ∀ s i, W.toCostGame.IsBestResponse i s (br s i))
    {π : (∀ i, S i) → ℝ} (hπ : CostGame.IsBestResponseStationary br π) (s' : ∀ i, S i) :
    ∑ s, π s * W.toCostGame.socialCost s ≤
      2 * ((d : ℝ) + 1) * (4 * (d : ℝ) + 5) ^ d * W.toCostGame.socialCost s' := by
  have hd_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hαμ : ((d : ℝ) + 1) * (1 / (2 * ((d : ℝ) + 1))) = 1 / 2 := by field_simp
  have hbound := (isSmooth_sink_of_hasPolynomialLatencies hw h)
    |>.expected_socialCost_le_of_isBestResponseStationary
      (hasBoundedUnilateralExternality_of_hasPolynomialLatencies hw h) hd_pos.le
      (by linarith) hbr hπ s'
  rwa [show ((d : ℝ) + 1) * (4 * (d : ℝ) + 5) ^ d /
      (1 - ((d : ℝ) + 1) * (1 / (2 * ((d : ℝ) + 1)))) =
      2 * ((d : ℝ) + 1) * (4 * (d : ℝ) + 5) ^ d by rw [hαμ]; ring] at hbound

/-- **End-to-end sink-equilibrium existence and `d^{O(d)}` PoA guarantee**
([GoemansMirrokniVetta2005]; [Roughgarden2007Routing], Remark 18.26, way 3, p. 477): every finite
nonempty weighted degree-`d` polynomial congestion game admits a sink equilibrium `Q` and a
best-response stationary distribution `π` supported on `Q` whose expected social cost is at most
`2 * (d + 1) * (4 d + 5) ^ d * socialCost s'` for every profile `s'`. -/
theorem exists_sinkEquilibrium_and_stationary_socialCost_le_hasPolynomialLatencies
    [Nonempty ι] [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] {d : ℕ}
    (hw : ∀ i, 0 ≤ W.weight i) (h : W.HasPolynomialLatencies d) :
    ∃ (Q : Set (∀ i, S i)) (pol : W.toCostGame.BestResponsePolicy) (π : (∀ i, S i) → ℝ),
      W.toCostGame.IsSinkEquilibrium Q ∧
      CostGame.IsBestResponseStationary pol.choose π ∧
      (∀ s, s ∉ Q → π s = 0) ∧
      ∀ s', ∑ s, π s * W.toCostGame.socialCost s ≤
        2 * ((d : ℝ) + 1) * (4 * (d : ℝ) + 5) ^ d * W.toCostGame.socialCost s' := by
  obtain ⟨Q, hQ⟩ := W.toCostGame.exists_isSinkEquilibrium
  obtain ⟨pol⟩ := W.toCostGame.exists_bestResponsePolicy
  obtain ⟨π, hπ, hsupp⟩ := W.toCostGame.exists_isBestResponseStationary_supported pol hQ
  exact ⟨Q, pol, π, hQ, hπ, hsupp, fun s' =>
    expected_socialCost_le_of_isBestResponseStationary_hasPolynomialLatencies hw h
      pol.isBestResponse hπ s'⟩

/-- The Goemans–Mirrokni–Vetta pure-equilibrium counterexample `gmvGame`
([Roughgarden2007Routing], Example 18.7, p. 467) has nonnegative degree-`2` polynomial latencies. -/
theorem hasPolynomialLatencies_gmvGame : gmvGame.HasPolynomialLatencies 2 := by
  let coeff : Fin 6 → ℕ → ℝ
    | 0, 1 => 13 | 1, 0 => 44 | 1, 2 => 1 | 2, 0 => 33 | 2, 1 => 1
    | 3, 2 => 3 | 4, 2 => 6 | 5, 1 => 47 | _, _ => 0
  refine ⟨coeff, fun e j => ?_, fun e x => ?_⟩
  · fin_cases e <;> rcases j with _ | _ | _ | _ <;> norm_num [coeff]
  · fin_cases e <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, gmvGame, gmvLatency, sum_range_succ,
        sum_range_zero, coeff, pow_zero, pow_one] <;>
      ring

end SinkPoA

end Cslib.GameTheory.WeightedCongestionGame
