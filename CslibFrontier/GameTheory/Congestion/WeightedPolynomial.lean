/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Congestion.Polynomial
public import CslibFrontier.GameTheory.Congestion.Weighted
public import CslibFrontier.GameTheory.Strategic.SinkEquilibrium
public import CslibFrontier.GameTheory.Strategic.SmoothHierarchy
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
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
  refine ⟨fun e j => if j = 0 then b e else if j = 1 then a e else 0, fun e j => ?_, fun e x => ?_⟩
  · dsimp only; split_ifs <;> simp [ha e, hb e]
  · rw [hl]
    simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, ↓reduceIte,
      Nat.one_ne_zero]
    ring

/-- Polynomial latencies with nonnegative coefficients are nondecreasing on `[0, ∞)`. -/
theorem HasPolynomialLatencies.monotoneOn_latency {W : WeightedCongestionGame ι S E} {d : ℕ}
    (h : W.HasPolynomialLatencies d) (e : E) : MonotoneOn (W.latency e) (Set.Ici 0) := by
  obtain ⟨c, hc, hl⟩ := h
  intro x hx y _ hxy
  rw [hl, hl]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy j) (hc e j)

/-- Nonnegative weights and nonnegative polynomial latencies give nonnegative social cost. -/
theorem HasPolynomialLatencies.socialCost_nonneg [Fintype ι] [DecidableEq E] [Finite E]
    {W : WeightedCongestionGame ι S E} {d : ℕ} (h : W.HasPolynomialLatencies d)
    (hw : ∀ i, 0 ≤ W.weight i) (s : ∀ i, S i) : 0 ≤ W.toCostGame.socialCost s := by
  let := Fintype.ofFinite E
  obtain ⟨c, hc, hl⟩ := h
  rw [W.socialCost_toCostGame]
  exact sum_nonneg fun e _ => by
    have hload := W.load_nonneg hw s e
    rw [hl]
    exact mul_nonneg hload (sum_nonneg fun j _ => mul_nonneg (hc e j) (pow_nonneg hload j))

end PolynomialLatencies

/-! ### Real-load smoothness driver and `(λ_d, μ_d)`-smoothness (Remark 18.26 ways 1 & 2) -/

section Smoothness

variable {ι : Type*} {S : ι → Type*} {E : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq E]
  [Finite E] {W : WeightedCongestionGame ι S E}

private theorem isSmooth_of_real_latency_bound {lam μ : ℝ}
    (hw : ∀ i, 0 ≤ W.weight i)
    (hmono : ∀ e, MonotoneOn (W.latency e) (Set.Ici 0))
    (he : ∀ (e : E) (x z : ℝ), 0 ≤ x → 0 ≤ z →
      x * W.latency e (z + x) ≤ lam * (x * W.latency e x) + μ * (z * W.latency e z)) :
    W.toCostGame.IsSmooth lam μ := by
  let := Fintype.ofFinite E
  intro s s'
  have hstep1 : ∀ i : ι, W.toCostGame.cost i (Function.update s i (s' i)) ≤
      W.weight i * ∑ e ∈ W.resources i (s' i), W.latency e (W.load s e + W.load s' e) := by
    intro i
    rw [toCostGame_cost, unitCost, Function.update_self]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun e he_mem => ?_) (hw i)
    have hload_upd_nn : 0 ≤ W.load (Function.update s i (s' i)) e := W.load_nonneg hw _ e
    have hwi_le : W.weight i ≤ W.load s' e :=
      single_le_sum (fun j _ => hw j) (mem_filter.2 ⟨mem_univ i, he_mem⟩)
    have hle : W.load (Function.update s i (s' i)) e ≤ W.load s e + W.load s' e :=
      (W.load_update_le (hw i) (s' i) e).trans (by linarith)
    exact hmono e hload_upd_nn (add_nonneg (W.load_nonneg hw s e) (W.load_nonneg hw s' e)) hle
  calc ∑ i, W.toCostGame.cost i (Function.update s i (s' i))
      ≤ ∑ i, W.weight i * ∑ e ∈ W.resources i (s' i), W.latency e (W.load s e + W.load s' e) :=
        sum_le_sum fun i _ => hstep1 i
    _ = ∑ e, W.load s' e * W.latency e (W.load s e + W.load s' e) :=
        W.sum_weight_mul_sum_resources s' fun e => W.latency e (W.load s e + W.load s' e)
    _ ≤ ∑ e, (lam * (W.load s' e * W.latency e (W.load s' e)) +
          μ * (W.load s e * W.latency e (W.load s e))) :=
        sum_le_sum fun e _ => he e (W.load s' e) (W.load s e)
          (W.load_nonneg hw s' e) (W.load_nonneg hw s e)
    _ = lam * W.toCostGame.socialCost s' + μ * W.toCostGame.socialCost s := by
        rw [W.socialCost_toCostGame, W.socialCost_toCostGame, sum_add_distrib, mul_sum, mul_sum]

private theorem isSmooth_of_monomial_bound {d : ℕ} {lam μ : ℝ}
    (hw : ∀ i, 0 ≤ W.weight i) (h : W.HasPolynomialLatencies d)
    (hmono_bound : ∀ j ≤ d, ∀ x z : ℝ, 0 ≤ x → 0 ≤ z →
      x * (z + x) ^ j ≤ lam * x ^ (j + 1) + μ * z ^ (j + 1)) :
    W.toCostGame.IsSmooth lam μ := by
  refine isSmooth_of_real_latency_bound hw h.monotoneOn_latency fun e x z hx hz => ?_
  obtain ⟨c, hc, hl⟩ := h
  rw [hl, hl, hl, mul_sum, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have hbase := hmono_bound j hjd x z hx hz
  calc x * (c e j * (z + x) ^ j)
      = c e j * (x * (z + x) ^ j) := by ring
    _ ≤ c e j * (lam * x ^ (j + 1) + μ * z ^ (j + 1)) :=
        mul_le_mul_of_nonneg_left hbase (hc e j)
    _ = lam * (x * (c e j * x ^ j)) + μ * (z * (c e j * z ^ j)) := by ring

/-- **Weighted degree-`d` polynomial congestion games are `(λ_d, μ_d)`-smooth**
([AwerbuchAzarEpstein2005]; [AlandDumraufGairingMonienSchoppmann2006]; [Roughgarden2007Routing],
Remark 18.26, p. 477): reuses the real polynomial smoothness parameters `polynomialSmoothLam d` and
`polynomialSmoothMu d` of `CslibFrontier.GameTheory.Congestion.Polynomial`. -/
theorem isSmooth_of_hasPolynomialLatencies {d : ℕ} (hw : ∀ i, 0 ≤ W.weight i)
    (h : W.HasPolynomialLatencies d) :
    W.toCostGame.IsSmooth (CongestionGame.polynomialSmoothLam d)
      (CongestionGame.polynomialSmoothMu d) := by
  refine isSmooth_of_monomial_bound hw h fun j hjd x z hx hz => ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [pow_zero, zero_add, pow_one, mul_one]
    have hlam := CongestionGame.one_le_polynomialSmoothLam d
    have hmu := CongestionGame.polynomialSmoothMu_nonneg d
    nlinarith
  · exact (CongestionGame.mul_add_pow_le_polynomialSmooth hj hx hz).trans
      (add_le_add
        (mul_le_mul_of_nonneg_right (CongestionGame.polynomialSmoothLam_mono hjd) (pow_nonneg hx _))
        (mul_le_mul_of_nonneg_right (CongestionGame.polynomialSmoothMu_mono hjd) (pow_nonneg hz _)))

/-- **Pure Nash price of anarchy `φ_d ^ (d + 1)` for weighted degree-`d` polynomial congestion
games** ([Roughgarden2007Routing], Remark 18.26, way 1, p. 477). -/
theorem socialCost_le_of_isPureNash_hasPolynomialLatencies {d : ℕ} (hd : 1 ≤ d)
    (hw : ∀ i, 0 ≤ W.weight i) (h : W.HasPolynomialLatencies d)
    {s : ∀ i, S i} (hs : W.toCostGame.IsPureNash s) (s' : ∀ i, S i) :
    W.toCostGame.socialCost s ≤
      CongestionGame.polynomialRoot d ^ (d + 1) * W.toCostGame.socialCost s' := by
  simpa only [CongestionGame.polynomialSmoothRatio_eq hd] using
    (isSmooth_of_hasPolynomialLatencies hw h).socialCost_le_of_isPureNash
      (CongestionGame.polynomialSmoothMu_lt_one d) hs s'

/-- **Mixed Nash price of anarchy `φ_d ^ (d + 1)` for weighted degree-`d` polynomial congestion
games** ([AwerbuchAzarEpstein2005]; [Roughgarden2007Routing], Remark 18.26, way 2, p. 477). -/
theorem expected_socialCost_le_of_isMixedNash_hasPolynomialLatencies [∀ i, Fintype (S i)]
    {d : ℕ} (hd : 1 ≤ d) (hw : ∀ i, 0 ≤ W.weight i) (h : W.HasPolynomialLatencies d)
    {p : ∀ i, S i → ℝ} (hp : W.toCostGame.IsMixedNash p) (s' : ∀ i, S i) :
    ∑ s, productWeight p s * W.toCostGame.socialCost s ≤
      CongestionGame.polynomialRoot d ^ (d + 1) * W.toCostGame.socialCost s' := by
  simpa only [CongestionGame.polynomialSmoothRatio_eq hd] using
    (isSmooth_of_hasPolynomialLatencies hw h).expected_socialCost_le_of_isMixedNash
      (CongestionGame.polynomialSmoothMu_lt_one d) hp s'

/-- **Coarse correlated price of anarchy `φ_d ^ (d + 1)` for weighted degree-`d` polynomial
congestion games**. -/
theorem expected_socialCost_le_of_hasPolynomialLatencies {d : ℕ} (hd : 1 ≤ d)
    (hw : ∀ i, 0 ≤ W.weight i) (h : W.HasPolynomialLatencies d)
    {σ : Convexity.StdSimplex ℝ (∀ i, S i)} (hσ : W.toCostGame.IsCoarseCorrelatedEquilibrium σ)
    (s' : ∀ i, S i) :
    σ.weights.sum (fun s w => w * W.toCostGame.socialCost s) ≤
      CongestionGame.polynomialRoot d ^ (d + 1) * W.toCostGame.socialCost s' := by
  simpa only [CongestionGame.polynomialSmoothRatio_eq hd] using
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
  let := Fintype.ofFinite E
  exact (expected_socialCost_le_of_hasPolynomialLatencies hd hw h hσ s').trans
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (CongestionGame.polynomialRoot_pos d).le
        (CongestionGame.polynomialRoot_lt_succ hd).le (d + 1))
      (h.socialCost_nonneg hw s'))

end Smoothness

/-! ### Unilateral externality, small-`μ` smoothness, and sink PoA (Remark 18.26 way 3) -/

section SinkPoA

private theorem pow_add_sub_le_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ j : ℕ, (b + a) ^ (j + 1) - b ^ (j + 1) ≤ ((j : ℝ) + 1) * a * (b + a) ^ j
  | 0 => by simp
  | j + 1 => by
    have ih := pow_add_sub_le_mul ha hb j
    have hmul : b * ((b + a) ^ (j + 1) - b ^ (j + 1)) ≤
        b * (((j : ℝ) + 1) * a * (b + a) ^ j) := mul_le_mul_of_nonneg_left ih hb
    have hba : b * (b + a) ^ j ≤ (b + a) ^ (j + 1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) j)
    have hscaled : ((j : ℝ) + 1) * a * (b * (b + a) ^ j) ≤
        ((j : ℝ) + 1) * a * (b + a) ^ (j + 1) :=
      mul_le_mul_of_nonneg_left hba (by positivity)
    have hid : (b + a) ^ (j + 2) - b ^ (j + 2) =
        a * (b + a) ^ (j + 1) + b * ((b + a) ^ (j + 1) - b ^ (j + 1)) := by ring
    push_cast
    nlinarith

private theorem mul_pow_le_pow_add_sub {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) (j : ℕ) :
    w * (u + w) ^ j ≤ (u + w) ^ (j + 1) - u ^ (j + 1) := by
  have hpow : u ^ j ≤ (u + w) ^ j := pow_le_pow_left₀ hu (by linarith) j
  have hid : (u + w) ^ (j + 1) - u ^ (j + 1) =
      w * (u + w) ^ j + u * ((u + w) ^ j - u ^ j) := by ring
  nlinarith [mul_nonneg hu (sub_nonneg.2 hpow)]

variable {ι : Type*} {S : ι → Type*} {E : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq E]
  [Finite E] {W : WeightedCongestionGame ι S E}

/-- **Bounded unilateral externality `α = d + 1` for weighted degree-`d` polynomial congestion
games**: when player `i` switches from `s i` to `a`, total social cost changes by at most
`(d + 1) * cost i (update s i a) - cost i s`. -/
theorem hasBoundedUnilateralExternality_of_hasPolynomialLatencies {d : ℕ}
    (hw : ∀ i, 0 ≤ W.weight i) (h : W.HasPolynomialLatencies d) :
    W.toCostGame.HasBoundedUnilateralExternality ((d : ℝ) + 1) := by
  let := Fintype.ofFinite E
  obtain ⟨c, hc, hl⟩ := h
  intro s i a
  set s' := Function.update s i a
  have hcost_eq : ∀ (t : ∀ j, S j),
      W.toCostGame.cost i t =
        ∑ e : E, if e ∈ W.resources i (t i) then W.weight i * W.latency e (W.load t e) else 0 := by
    intro t
    rw [toCostGame_cost, unitCost, mul_sum, ← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [W.socialCost_toCostGame s', W.socialCost_toCostGame s, hcost_eq s', hcost_eq s,
    ← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun e _ => ?_
  have hupd := W.load_update s i a e
  have hwi := hw i
  have hls := W.load_nonneg hw s e
  have hls' := W.load_nonneg hw s' e
  have hs'i : s' i = a := Function.update_self i a s
  rw [hs'i]
  by_cases ha_mem : e ∈ W.resources i a <;> by_cases hs_mem : e ∈ W.resources i (s i)
  · -- Shared resource `e ∈ a ∩ s i`: load is unchanged.
    have hload_eq : W.load s' e = W.load s e := by
      simp only [s', hupd, ha_mem, hs_mem, ↓reduceIte]; ring
    simp only [ha_mem, hs_mem, ↓reduceIte, hload_eq, sub_self]
    have hlat_nn : 0 ≤ W.latency e (W.load s e) := by
      rw [hl]
      exact sum_nonneg fun j _ => mul_nonneg (hc e j) (pow_nonneg hls j)
    nlinarith [mul_nonneg hwi hlat_nn, Nat.cast_nonneg (α := ℝ) d]
  · -- Newly entered resource `e ∈ a \ s i`: load rises from `load s e` to `load s e + weight i`.
    have hload_eq : W.load s' e = W.load s e + W.weight i := by
      simp only [s', hupd, ha_mem, hs_mem, ↓reduceIte]; ring
    simp only [ha_mem, hs_mem, ↓reduceIte, sub_zero, hload_eq, hl, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun j hj => ?_
    have hjd : (j : ℝ) ≤ d := Nat.cast_le.2 (Nat.lt_succ_iff.1 (mem_range.1 hj))
    have hmon := pow_add_sub_le_mul hwi hls j
    have hstep : (W.load s e + W.weight i) ^ (j + 1) - W.load s e ^ (j + 1) ≤
        ((d : ℝ) + 1) * W.weight i * (W.load s e + W.weight i) ^ j :=
      hmon.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hwi) (pow_nonneg (by linarith) j))
    have hscaled := mul_le_mul_of_nonneg_left hstep (hc e j)
    calc (W.load s e + W.weight i) * (c e j * (W.load s e + W.weight i) ^ j) -
          W.load s e * (c e j * W.load s e ^ j)
        = c e j * ((W.load s e + W.weight i) ^ (j + 1) - W.load s e ^ (j + 1)) := by ring
      _ ≤ c e j * (((d : ℝ) + 1) * W.weight i * (W.load s e + W.weight i) ^ j) := hscaled
      _ = ((d : ℝ) + 1) * (W.weight i * (c e j * (W.load s e + W.weight i) ^ j)) := by ring
  · -- Departed resource `e ∈ s i \ a`: load drops from `load s' e + weight i` to `load s' e`.
    have hload_eq : W.load s e = W.load s' e + W.weight i := by
      simp only [s', hupd, ha_mem, hs_mem, ↓reduceIte]; ring
    simp only [ha_mem, hs_mem, ↓reduceIte, mul_zero, zero_sub, hload_eq, hl, mul_sum,
      ← sum_sub_distrib, ← sum_neg_distrib]
    refine sum_le_sum fun j _ => ?_
    have hmon := mul_pow_le_pow_add_sub hls' hwi j
    have hscaled := mul_le_mul_of_nonneg_left hmon (hc e j)
    calc W.load s' e * (c e j * W.load s' e ^ j) -
          (W.load s' e + W.weight i) * (c e j * (W.load s' e + W.weight i) ^ j)
        = -(c e j * ((W.load s' e + W.weight i) ^ (j + 1) - W.load s' e ^ (j + 1))) := by ring
      _ ≤ -(c e j * (W.weight i * (W.load s' e + W.weight i) ^ j)) := neg_le_neg hscaled
      _ = -(W.weight i * (c e j * (W.load s' e + W.weight i) ^ j)) := by ring
  · -- Unused resource `e ∉ a ∪ s i`: load is unchanged.
    have hload_eq : W.load s' e = W.load s e := by
      simp only [s', hupd, ha_mem, hs_mem, ↓reduceIte]; ring
    simp [ha_mem, hs_mem, hload_eq]

/-- Elementary real monomial inequality with small `μ = 1 / (2 * (d + 1))` tailored to sink
equilibria (where `α = d + 1` requires `α * μ < 1`). -/
theorem mul_add_pow_le_sinkSmooth {j d : ℕ} (hjd : j ≤ d) {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    x * (z + x) ^ j ≤
      (4 * (d : ℝ) + 5) ^ d * x ^ (j + 1) + (1 / (2 * ((d : ℝ) + 1))) * z ^ (j + 1) := by
  have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hbase_ge1 : (1 : ℝ) ≤ 4 * (d : ℝ) + 5 := by linarith
  rcases le_or_gt z ((4 * (d : ℝ) + 4) * x) with hzx | hzx
  · have hpow : (z + x) ^ j ≤ ((4 * (d : ℝ) + 5) * x) ^ j :=
      pow_le_pow_left₀ (by linarith) (by linarith) j
    have hcoef : (4 * (d : ℝ) + 5) ^ j ≤ (4 * (d : ℝ) + 5) ^ d :=
      pow_le_pow_right₀ hbase_ge1 hjd
    have hterm1 : x * (z + x) ^ j ≤ (4 * (d : ℝ) + 5) ^ d * x ^ (j + 1) :=
      calc x * (z + x) ^ j
          ≤ x * ((4 * (d : ℝ) + 5) * x) ^ j := mul_le_mul_of_nonneg_left hpow hx
        _ = (4 * (d : ℝ) + 5) ^ j * x ^ (j + 1) := by rw [mul_pow]; ring
        _ ≤ (4 * (d : ℝ) + 5) ^ d * x ^ (j + 1) :=
            mul_le_mul_of_nonneg_right hcoef (pow_nonneg hx _)
    have hterm2 : 0 ≤ (1 / (2 * ((d : ℝ) + 1))) * z ^ (j + 1) := by positivity
    linarith
  · set u : ℝ := 1 / (4 * ((d : ℝ) + 1))
    have hu_pos : 0 < u := by positivity
    have hu_lt1 : u < 1 := by
      dsimp only [u]
      rw [div_lt_one (by positivity)]
      linarith
    have h1mu_pos : 0 < 1 - u := sub_pos.2 hu_lt1
    have h1pu_le : 1 + u ≤ (1 - u)⁻¹ := by
      rw [← one_div, le_div_iff₀ h1mu_pos]
      nlinarith [sq_nonneg u]
    have hbern : 1 - (j : ℝ) * u ≤ (1 - u) ^ j := by
      have := one_add_mul_le_pow (a := -u) (by linarith) j
      simpa [sub_eq_add_neg, mul_neg] using this
    have hju : (j : ℝ) * u ≤ 1 / 4 := by
      have hj_le : (j : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast (hjd.trans (Nat.le_succ d))
      dsimp only [u]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hpow_lb : (1 / 2 : ℝ) ≤ (1 - u) ^ j := by linarith
    have h1pu_pow : (1 + u) ^ j ≤ 2 := by
      calc (1 + u) ^ j
          ≤ ((1 - u)⁻¹) ^ j := pow_le_pow_left₀ (by linarith) h1pu_le j
        _ = ((1 - u) ^ j)⁻¹ := inv_pow (1 - u) j
        _ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hpow_lb
        _ = 2 := by norm_num
    have hzx_le : x ≤ u * z := by
      dsimp only [u]
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      linarith
    have hsum_le : z + x ≤ (1 + u) * z := by linarith
    have hterm2 : x * (z + x) ^ j ≤ (1 / (2 * ((d : ℝ) + 1))) * z ^ (j + 1) :=
      calc x * (z + x) ^ j
          ≤ (u * z) * ((1 + u) * z) ^ j :=
            mul_le_mul hzx_le (pow_le_pow_left₀ (by linarith) hsum_le j)
              (pow_nonneg (by linarith) j) (mul_nonneg hu_pos.le hz)
        _ = (u * (1 + u) ^ j) * z ^ (j + 1) := by rw [mul_pow]; ring
        _ ≤ (u * 2) * z ^ (j + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1pu_pow hu_pos.le)
              (pow_nonneg hz _)
        _ = (1 / (2 * ((d : ℝ) + 1))) * z ^ (j + 1) := by
            dsimp only [u]; field_simp; ring
    have hterm1 : 0 ≤ (4 * (d : ℝ) + 5) ^ d * x ^ (j + 1) := by positivity
    linarith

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
  have hαμ : ((d : ℝ) + 1) * (1 / (2 * ((d : ℝ) + 1))) < 1 := by
    have : ((d : ℝ) + 1) * (1 / (2 * ((d : ℝ) + 1))) = 1 / 2 := by field_simp
    linarith
  have hbound := (isSmooth_sink_of_hasPolynomialLatencies hw h)
    |>.expected_socialCost_le_of_isBestResponseStationary
      (hasBoundedUnilateralExternality_of_hasPolynomialLatencies hw h) hd_pos.le hαμ hbr hπ s'
  have hcoef : ((d : ℝ) + 1) * (4 * (d : ℝ) + 5) ^ d /
      (1 - ((d : ℝ) + 1) * (1 / (2 * ((d : ℝ) + 1)))) =
      2 * ((d : ℝ) + 1) * (4 * (d : ℝ) + 5) ^ d := by
    field_simp
    ring
  rwa [hcoef] at hbound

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
    | 0, 1 => 13
    | 1, 0 => 44
    | 1, 2 => 1
    | 2, 0 => 33
    | 2, 1 => 1
    | 3, 2 => 3
    | 4, 2 => 6
    | 5, 1 => 47
    | _, _ => 0
  refine ⟨coeff, fun e j => ?_, fun e x => ?_⟩
  · fin_cases e <;> rcases j with _ | _ | _ | _ <;> norm_num [coeff]
  · fin_cases e <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, gmvGame, gmvLatency, sum_range_succ,
        sum_range_zero, coeff, pow_zero, pow_one] <;>
      ring

end SinkPoA

end Cslib.GameTheory.WeightedCongestionGame
